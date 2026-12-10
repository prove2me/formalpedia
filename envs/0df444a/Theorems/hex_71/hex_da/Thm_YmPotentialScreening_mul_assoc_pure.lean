-- Prove2me | Theorems.hex_71.hex_da.Thm_YmPotentialScreening_mul_assoc_pure
-- name    : YmPotentialScreening.mul_assoc_pure
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:28:30.49386+00:00
-- url     : https://prove2.me/theorems/71da641a-60db-55aa-a0ea-c32cf568b976
-- title:
--   Mul assoc pure (ARR-2026-5X5WNY29FY9HD9T9)
-- statement:
--   Formalized theorem `YmPotentialScreening.mul_assoc_pure` from **Exact All-Coupling Static Potential Concavity, Plaquette-to-Tension Upper Bounds sigma_fund <= -ln P_d, and Universal Adjoint String Breaking sigma_adj = 0 in d-Dimensional SU(N) Lattice Yang-Mills Theory** (`ARR-2026-5X5WNY29FY9HD9T9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/PotentialScreeningCerts.lean` (`ARR-2026-5X5WNY29FY9HD9T9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-Coupling Static Potential Concavity, Plaquette-to-Tension Upper Bounds sigma_fund <= -ln P_d, and Universal Adjoint String Breaking sigma_adj = 0 in d", AIRR.SCIENCE record ARR-2026-5X5WNY29FY9HD9T9, https://airr.science/papers/ARR-2026-5X5WNY29FY9HD9T9/ (DOI: 10.5281/zenodo.24653395) — src/lean/PotentialScreeningCerts.lean#L74-L79

import Definitions.hex_44.hex_48.Def_PotentialScreeningCerts_9HD9T9

open YmPotentialScreening

theorem YmPotentialScreening.mul_assoc_pure (a b c : Nat) : (a * b) * c = a * (b * c) := by sorry
