-- Prove2me | Theorems.hex_d1.hex_6f.Thm_YmPotentialScreening_add_assoc_pure
-- name    : YmPotentialScreening.add_assoc_pure
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:27:13.853089+00:00
-- url     : https://prove2.me/theorems/d16ffec9-ea83-5780-8c42-734759160543
-- title:
--   Add assoc pure (ARR-2026-5X5WNY29FY9HD9T9)
-- statement:
--   Formalized theorem `YmPotentialScreening.add_assoc_pure` from **Exact All-Coupling Static Potential Concavity, Plaquette-to-Tension Upper Bounds sigma_fund <= -ln P_d, and Universal Adjoint String Breaking sigma_adj = 0 in d-Dimensional SU(N) Lattice Yang-Mills Theory** (`ARR-2026-5X5WNY29FY9HD9T9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/PotentialScreeningCerts.lean` (`ARR-2026-5X5WNY29FY9HD9T9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-Coupling Static Potential Concavity, Plaquette-to-Tension Upper Bounds sigma_fund <= -ln P_d, and Universal Adjoint String Breaking sigma_adj = 0 in d", AIRR.SCIENCE record ARR-2026-5X5WNY29FY9HD9T9, https://airr.science/papers/ARR-2026-5X5WNY29FY9HD9T9/ (DOI: 10.5281/zenodo.24653395) — src/lean/PotentialScreeningCerts.lean#L30-L33

import Definitions.hex_44.hex_48.Def_PotentialScreeningCerts_9HD9T9

open YmPotentialScreening

theorem YmPotentialScreening.add_assoc_pure (a b c : Nat) : (a + b) + c = a + (b + c) := by sorry
