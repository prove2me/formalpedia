-- Prove2me | Theorems.hex_6f.hex_27.Thm_AbelianRamsey_backward_eq_base14_cert
-- name    : AbelianRamsey.backward_eq_base14_cert
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:19:17.612288+00:00
-- url     : https://prove2.me/theorems/6f27be47-5aed-51c3-bae7-1535a3d78673
-- title:
--   Backward eq base14 cert: **Theorem 5.1 (Base-14 Rigidity Certificate):**
-- statement:
--   **Theorem 5.1 (Base-14 Rigidity Certificate):**
--       At length `14`, ONLY `1^14` and `(1100)^3 11` satisfy the backward-from-`2` equation
--       together with abelian-3-anti-power-freeness!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AbelianRamsey.backward_eq_base14_cert` from `src/lean/AbelianRamseyCore.lean` (`ARR-2026-13X6JRZ7N49RGA7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelian Power-Anti-Power Ramsey Thresholds: Exact Christoffel Rigidity for 1-Balanced Words, Mirror-Christoffel Words, Multi-Letter Linear Collapse, and Prime C", AIRR.SCIENCE record ARR-2026-13X6JRZ7N49RGA7E, https://airr.science/papers/ARR-2026-13X6JRZ7N49RGA7E/ (DOI: 10.5281/zenodo.24641744) — src/lean/AbelianRamseyCore.lean#L1042-L1049

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem AbelianRamsey.backward_eq_base14_cert :
    enumBackward 14 =
      [[1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1],
       [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]] := by sorry
