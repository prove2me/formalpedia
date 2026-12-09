-- Prove2me | Theorems.hex_76.hex_d6.Thm_ParityPackingRigidityCore_thm_amgm_cube_raw
-- name    : ParityPackingRigidityCore.thm_amgm_cube_raw
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T21:27:51.84297+00:00
-- url     : https://prove2.me/theorems/76d64bbd-8f9a-5a04-b66a-f46931cc7b6a
-- title:
--   Thm amgm cube raw: Constructive pure-integer cubic AM-GM inequality (zero subtraction):
-- statement:
--   Constructive pure-integer cubic AM-GM inequality (zero subtraction):
--   27 * A * B^2 <= (A + 2 * B)^3 for ALL A, B : Nat (proof via (A - B)^2 * (A + 8*B) >= 0).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ParityPackingRigidityCore.thm_amgm_cube_raw` from `src/lean/ParityPackingRigidityCore.lean` (`ARR-2026-0AYXQNJZVJ9F19NQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Parity-Induced Packing Rigidity and Exact Second-Order Separation for Multi-Intersection Set-Coloring Ramsey Numbers R(2K_2; r, t+1, t)", AIRR.SCIENCE record ARR-2026-0AYXQNJZVJ9F19NQ, https://airr.science/papers/ARR-2026-0AYXQNJZVJ9F19NQ/ (DOI: 10.5281/zenodo.24731612) â€” src/lean/ParityPackingRigidityCore.lean#L236-L325

import Definitions.hex_e7.hex_b3.Def_ParityPackingRigidityCore_9F19NQ

open ParityPackingRigidityCore

theorem ParityPackingRigidityCore.thm_amgm_cube_raw (A B : Nat) :
    27 * (A * (B * B)) ≤ (A + 2 * B) * (A + 2 * B) * (A + 2 * B) := by sorry
