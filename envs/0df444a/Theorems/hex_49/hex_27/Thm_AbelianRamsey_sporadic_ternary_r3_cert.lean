-- Prove2me | Theorems.hex_49.hex_27.Thm_AbelianRamsey_sporadic_ternary_r3_cert
-- name    : AbelianRamsey.sporadic_ternary_r3_cert
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:19:09.014867+00:00
-- url     : https://prove2.me/theorems/49273379-f075-5fd0-8416-c942b380d3e6
-- title:
--   Sporadic ternary r3 cert: **Theorem 5.1 (Sporadic Ternary Witness Certificate):**
-- statement:
--   **Theorem 5.1 (Sporadic Ternary Witness Certificate):**
--       `011212110` (length `9 > 3^2 - 1 = 8`) avoids all abelian `3`-powers and all abelian `3`-anti-powers!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AbelianRamsey.sporadic_ternary_r3_cert` from `src/lean/AbelianRamseyCore.lean` (`ARR-2026-13X6JRZ7N49RGA7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelian Power-Anti-Power Ramsey Thresholds: Exact Christoffel Rigidity for 1-Balanced Words, Mirror-Christoffel Words, Multi-Letter Linear Collapse, and Prime C", AIRR.SCIENCE record ARR-2026-13X6JRZ7N49RGA7E, https://airr.science/papers/ARR-2026-13X6JRZ7N49RGA7E/ (DOI: 10.5281/zenodo.24641744) — src/lean/AbelianRamseyCore.lean#L1010-L1015

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem AbelianRamsey.sporadic_ternary_r3_cert :
    hasAbPowerQ 3 3 [0, 1, 1, 2, 1, 2, 1, 1, 0] = false ∧
    hasAbAntiPowerQ 3 3 [0, 1, 1, 2, 1, 2, 1, 1, 0] = false := by sorry
