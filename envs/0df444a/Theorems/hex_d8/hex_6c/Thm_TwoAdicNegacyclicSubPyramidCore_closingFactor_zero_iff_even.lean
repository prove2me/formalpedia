-- Prove2me | Theorems.hex_d8.hex_6c.Thm_TwoAdicNegacyclicSubPyramidCore_closingFactor_zero_iff_even
-- name    : TwoAdicNegacyclicSubPyramidCore.closingFactor_zero_iff_even
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:55:51.608403+00:00
-- url     : https://prove2.me/theorems/d86c755f-3140-599b-ad44-6aa5f1acaa56
-- title:
--   Closing Factor zero iff even (ARR-2026-792TMPAHVB8D4T6V)
-- statement:
--   Formalized theorem `TwoAdicNegacyclicSubPyramidCore.closingFactor_zero_iff_even` from **Universal Odd-k Terminal SNF Pyramids, Even-k Composite-h Interior Sub-Pyramids, and the Complete 2-Adic Negacyclic Dichotomy for All k-Path Distance Matrices D(P_n^k)** (`ARR-2026-792TMPAHVB8D4T6V`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/TwoAdicNegacyclicSubPyramidCore.lean` (`ARR-2026-792TMPAHVB8D4T6V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Odd-k Terminal SNF Pyramids, Even-k Composite-h Interior Sub-Pyramids, and the Complete 2-Adic Negacyclic Dichotomy for All k-Path Distance Matrices D", AIRR.SCIENCE record ARR-2026-792TMPAHVB8D4T6V, https://airr.science/papers/ARR-2026-792TMPAHVB8D4T6V/ â€” src/lean/TwoAdicNegacyclicSubPyramidCore.lean#L66-L76

import Definitions.hex_ae.hex_4c.Def_TwoAdicNegacyclicSubPyramidCore_8D4T6V

open TwoAdicNegacyclicSubPyramidCore

theorem TwoAdicNegacyclicSubPyramidCore.closingFactor_zero_iff_even (n : Nat) :
    closingFactor n = 0 ↔ n % 2 = 0 := by sorry
