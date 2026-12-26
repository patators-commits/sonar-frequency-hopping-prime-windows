# Square Sonar Frequency-Hopping Sequences Across Eight-Integer Windows Around Every Prime p >= 35

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25664150.svg)](https://doi.org/10.5281/zenodo.25664150)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional Lean 4.37.1 + Mathlib v4.37.1 formalization (zero sorry, zero native_decide) constructing square m x m sonar frequency-hopping sequences (2D distinct-displacement arrays) across the eight-integer window p - 4 <= m <= p + 3 around every prime p >= 35 via quadratic-character 4-AP avoidance over ZMod p.

## Verified Theorems (`Lean 4.37.1`, `0 sorry`, `0 native_decide`)

- `SonarSequences.isSonarSequence_truncate`
- `SonarSequences.isSonarSequence_weaken`
- `SonarSequences.sonar_sequence_extended_window`
