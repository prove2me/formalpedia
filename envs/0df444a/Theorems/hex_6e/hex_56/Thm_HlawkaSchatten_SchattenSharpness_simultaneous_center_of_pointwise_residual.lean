-- Prove2me | Theorems.hex_6e.hex_56.Thm_HlawkaSchatten_SchattenSharpness_simultaneous_center_of_pointwise_residual
-- name    : HlawkaSchatten.SchattenSharpness.simultaneous_center_of_pointwise_residual
-- status  : Proved
-- author  : @DavidDenisov
-- created : 2026-12-18T00:32:09.616116+00:00
-- url     : https://prove2.me/theorems/6e56a680-f3fc-53ba-bd30-01a3348e8b6d
-- title:
--   A simultaneous Hlawka center from one good residual at each normalized mixture
-- statement:
--   Let $F_1,F_2,F_3$ be in the closed unit ball of a real normed space $E$ and $0<\beta\le1$. For any probability vector $x=(x_1,x_2,x_3)$ define
--   $$
--    U(x)=\sum_i x_iF_i,\qquad B(x)=\frac{\beta}{\max(\beta,\|U(x)\|)}U(x).
--   $$
--   Suppose that for every $x$ at least one of the three pairs $j<k$ satisfies
--   $$
--    \|F_j+F_k-B(x)\|\le2-\beta.
--   $$
--   Then a single $B$ of norm at most $\beta$ satisfies all three bounds at once.
--
--   In the matrix Hlawka mission the intended application takes $E$ to be the real dual of a Schatten space and $\beta=1/K_p$. The theorem supplies the simultaneous choice of center once the pointwise inequality has been established.
-- source:
--   Matrix Hlawka mission https://prove2.me/missions/49b70bc2-47db-4a02-9c0e-09cb693faab8 • Real symmetric reduction https://prove2.me/theorems/f23e26b6-a96a-4703-a78f-9238713ef33a. New formulation by Codex, drawing on Ezzeri Esa’s Schatten and cyclic definitions and the Prove2Me diagonal campaign.

import Mathlib.Analysis.Normed.Module.Basic

theorem HlawkaSchatten.SchattenSharpness.simultaneous_center_of_pointwise_residual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℝ) (hb : 0 < β) (hb1 : β ≤ 1)
    (F G H : E) (hF : ‖F‖ ≤ 1) (hG : ‖G‖ ≤ 1) (hH : ‖H‖ ≤ 1)
    (pointwise : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x+y+z=1 →
      let U := x • F + y • G + z • H
      let B := (β / max β ‖U‖) • U
      ‖G+H-B‖ ≤ 2-β ∨ ‖F+H-B‖ ≤ 2-β ∨ ‖F+G-B‖ ≤ 2-β) :
    ∃ B : E, ‖B‖ ≤ β ∧ ‖G+H-B‖ ≤ 2-β ∧ ‖F+H-B‖ ≤ 2-β ∧ ‖F+G-B‖ ≤ 2-β := by sorry
