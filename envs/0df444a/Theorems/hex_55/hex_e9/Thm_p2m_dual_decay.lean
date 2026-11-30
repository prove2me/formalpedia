-- Prove2me | Theorems.hex_55.hex_e9.Thm_p2m_dual_decay
-- name    : p2m_dual_decay
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-19T16:44:10.976233+00:00
-- url     : https://prove2.me/theorems/55e97026-8273-45dd-872b-9cb0a731972b
-- title:
--   p2m_dual_decay
-- statement:
--   Automatically extracted helper theorem p2m_dual_decay from oversized parent candidate 8dd656f44d22286e459e436fb88ab1de64c601aa0da72161df7a65c8b57e3648.
-- source:
--   candidate-decomposition:c32d94c0-348c-428c-b709-764f95b9fc8d:8dd656f44d22286e459e436fb88ab1de64c601aa0da72161df7a65c8b57e3648

import Mathlib
import Definitions.hex_18.hex_28.Def_VanderbeiLP_PathFollowing_PathFollowingMethod
import Theorems.hex_07.hex_a8.Thm_p2m_stepLength_le_one
import Theorems.hex_f5.hex_d9.Thm_p2m_dual_step_contraction
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true
open Matrix VanderbeiLP.PathFollowing
open scoped VanderbeiLP.PathFollowing

theorem p2m_dual_decay {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (δ r t : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hr0 : 0 < r) (hr1 : r < 1)
    (s d : ℕ → PDPoint m n) (K : ℕ)
    (hstep : ∀ k ≤ K, IsPathFollowingStep A b c δ r (s k) (d k) (s (k + 1)))
    (hθ : ∀ k ≤ K, t ≤ stepLength r (s k) (d k)) :
    ∀ k ≤ K, norm1 (dualInfeas A c (s k)) ≤ (1 - t) ^ k * norm1 (dualInfeas A c (s 0)) := by sorry
