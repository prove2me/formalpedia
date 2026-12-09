-- Prove2me | Theorems.hex_da.hex_55.Thm_TwoAdicNegacyclicSubPyramidCore_thm3_subpyramid_window_and_carry_free_arithmetic
-- name    : TwoAdicNegacyclicSubPyramidCore.thm3_subpyramid_window_and_carry_free_arithmetic
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:56:22.264031+00:00
-- url     : https://prove2.me/theorems/da557dd1-6119-501b-aa44-cba4b5ad198e
-- title:
--   Thm3 subpyramid window and carry free arithmetic: Theorem 3: Universal carry-free window arithmetic for interior sub-pyramids
-- statement:
--   Theorem 3: Universal carry-free window arithmetic for interior sub-pyramids.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwoAdicNegacyclicSubPyramidCore.thm3_subpyramid_window_and_carry_free_arithmetic` from `src/lean/TwoAdicNegacyclicSubPyramidCore.lean` (`ARR-2026-792TMPAHVB8D4T6V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Odd-k Terminal SNF Pyramids, Even-k Composite-h Interior Sub-Pyramids, and the Complete 2-Adic Negacyclic Dichotomy for All k-Path Distance Matrices D", AIRR.SCIENCE record ARR-2026-792TMPAHVB8D4T6V, https://airr.science/papers/ARR-2026-792TMPAHVB8D4T6V/ â€” src/lean/TwoAdicNegacyclicSubPyramidCore.lean#L242-L318

import Definitions.hex_ae.hex_4c.Def_TwoAdicNegacyclicSubPyramidCore_8D4T6V

open TwoAdicNegacyclicSubPyramidCore

theorem TwoAdicNegacyclicSubPyramidCore.thm3_subpyramid_window_and_carry_free_arithmetic (h q : Nat) (hh : 1 ≤ h) :
    let g := Nat.gcd (q + 1) h
    let a0 := (q + 1) / h
    let r0 := (q + 1) % h
    (g ∣ r0) ∧
    (∀ w : Nat, w < g → r0 + w < h) ∧
    (∀ w : Nat, w < g →
      (q * (h + 1) + 1 + w) / h = q + a0 ∧
      (q * (h + 1) + 1 + w) % h = r0 + w) ∧
    (0 < r0 → ∀ w : Nat, 1 ≤ w → w ≤ g →
      (q * (h + 1) + 1 - w) / h = q + a0 ∧
      (q * (h + 1) + 1 - w) % h = r0 - w) ∧
    (r0 = 0 → ∀ w : Nat, 1 ≤ w → w ≤ g →
      (q * (h + 1) + 1 - w) / h = q + a0 - 1 ∧
      (q * (h + 1) + 1 - w) % h = h - w) := by sorry
