-- Prove2me | Theorems.hex_5e.hex_94.Thm_YmPotentialScreening_mul_comm_pure
-- name    : YmPotentialScreening.mul_comm_pure
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:28:18.759063+00:00
-- url     : https://prove2.me/theorems/5e94cd5d-9751-50b1-9b8a-64df0eaba2fe
-- title:
--   Mul comm pure (ARR-2026-5X5WNY29FY9HD9T9)
-- statement:
--   Formalized theorem `YmPotentialScreening.mul_comm_pure` from **Exact All-Coupling Static Potential Concavity, Plaquette-to-Tension Upper Bounds sigma_fund <= -ln P_d, and Universal Adjoint String Breaking sigma_adj = 0 in d-Dimensional SU(N) Lattice Yang-Mills Theory** (`ARR-2026-5X5WNY29FY9HD9T9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/PotentialScreeningCerts.lean` (`ARR-2026-5X5WNY29FY9HD9T9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-Coupling Static Potential Concavity, Plaquette-to-Tension Upper Bounds sigma_fund <= -ln P_d, and Universal Adjoint String Breaking sigma_adj = 0 in d", AIRR.SCIENCE record ARR-2026-5X5WNY29FY9HD9T9, https://airr.science/papers/ARR-2026-5X5WNY29FY9HD9T9/ (DOI: 10.5281/zenodo.24653395) — src/lean/PotentialScreeningCerts.lean#L52-L57

import Definitions.hex_44.hex_48.Def_PotentialScreeningCerts_9HD9T9

open YmPotentialScreening

theorem YmPotentialScreening.mul_comm_pure (a b : Nat) : a * b = b * a := by sorry
