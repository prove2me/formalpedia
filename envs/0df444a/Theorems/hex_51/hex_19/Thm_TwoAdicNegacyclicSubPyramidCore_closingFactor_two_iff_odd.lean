-- Prove2me | Theorems.hex_51.hex_19.Thm_TwoAdicNegacyclicSubPyramidCore_closingFactor_two_iff_odd
-- name    : TwoAdicNegacyclicSubPyramidCore.closingFactor_two_iff_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:56:02.864889+00:00
-- url     : https://prove2.me/theorems/5119abf2-0169-5fc3-8bd8-140f22aaf75c
-- title:
--   Closing Factor two iff odd (ARR-2026-792TMPAHVB8D4T6V)
-- statement:
--   Formalized theorem `TwoAdicNegacyclicSubPyramidCore.closingFactor_two_iff_odd` from **Universal Odd-k Terminal SNF Pyramids, Even-k Composite-h Interior Sub-Pyramids, and the Complete 2-Adic Negacyclic Dichotomy for All k-Path Distance Matrices D(P_n^k)** (`ARR-2026-792TMPAHVB8D4T6V`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/TwoAdicNegacyclicSubPyramidCore.lean` (`ARR-2026-792TMPAHVB8D4T6V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Odd-k Terminal SNF Pyramids, Even-k Composite-h Interior Sub-Pyramids, and the Complete 2-Adic Negacyclic Dichotomy for All k-Path Distance Matrices D", AIRR.SCIENCE record ARR-2026-792TMPAHVB8D4T6V, https://airr.science/papers/ARR-2026-792TMPAHVB8D4T6V/ â€” src/lean/TwoAdicNegacyclicSubPyramidCore.lean#L78-L92

import Definitions.hex_ae.hex_4c.Def_TwoAdicNegacyclicSubPyramidCore_8D4T6V

open TwoAdicNegacyclicSubPyramidCore

theorem TwoAdicNegacyclicSubPyramidCore.closingFactor_two_iff_odd (n : Nat) :
    closingFactor n = 2 ↔ n % 2 = 1 := by sorry
