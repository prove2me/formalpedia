-- Prove2me | Theorems.hex_76.hex_3c.Thm_TwoAdicNegacyclicSubPyramidCore_thm1_odd_terminal_apex_and_diagonal_arithmetic
-- name    : TwoAdicNegacyclicSubPyramidCore.thm1_odd_terminal_apex_and_diagonal_arithmetic
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:56:13.216449+00:00
-- url     : https://prove2.me/theorems/763c55df-cfe8-537d-8c2c-dd5e1595c00b
-- title:
--   Thm1 odd terminal apex and diagonal arithmetic: Theorem 1: Universal odd-k terminal apex index & diagonal perturbation arithmetic
-- statement:
--   Theorem 1: Universal odd-k terminal apex index & diagonal perturbation arithmetic.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwoAdicNegacyclicSubPyramidCore.thm1_odd_terminal_apex_and_diagonal_arithmetic` from `src/lean/TwoAdicNegacyclicSubPyramidCore.lean` (`ARR-2026-792TMPAHVB8D4T6V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Odd-k Terminal SNF Pyramids, Even-k Composite-h Interior Sub-Pyramids, and the Complete 2-Adic Negacyclic Dichotomy for All k-Path Distance Matrices D", AIRR.SCIENCE record ARR-2026-792TMPAHVB8D4T6V, https://airr.science/papers/ARR-2026-792TMPAHVB8D4T6V/ â€” src/lean/TwoAdicNegacyclicSubPyramidCore.lean#L94-L192

import Definitions.hex_ae.hex_4c.Def_TwoAdicNegacyclicSubPyramidCore_8D4T6V

open TwoAdicNegacyclicSubPyramidCore

theorem TwoAdicNegacyclicSubPyramidCore.thm1_odd_terminal_apex_and_diagonal_arithmetic (r t : Nat) :
    let k := 2 * r + 3
    let h := 2 * r + 2
    let Lk := 2 * k * h
    let N0 := t * Lk + Lk - h
    (∀ w : Nat, w < h →
      N0 + w = (2 * t * h + 2 * h - 1) * k + (w + 1) ∧
      N0 + w = (2 * t * k + 2 * k - 1) * h + w ∧
      (2 * t * k + 2 * k - 1) % 2 = 1) ∧
    (N0 - 1 = (2 * t * h + 2 * h - 1) * k ∧
     N0 - 1 = (2 * t * k + 2 * k - 2) * h + (h - 1) ∧
     (2 * t * k + 2 * k - 2) % 2 = 0) ∧
    (∀ w : Nat, 2 ≤ w → w ≤ h →
      N0 - w = (2 * t * h + 2 * h - 2) * k + (k + 1 - w) ∧
      N0 - w = (2 * t * k + 2 * k - 2) * h + (h - w)) := by sorry
