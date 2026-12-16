-- Prove2me | Theorems.hex_5d.hex_6f.Thm_Sublemma_MO_mo_279602
-- name    : Sublemma.MO.mo_279602
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:15:40.697751+00:00
-- url     : https://prove2.me/theorems/5d6f0784-60ed-50a0-b96c-7a789ee1adad
-- title:
--   A sharp bound for a sum of complex powers on the unit circle
-- statement:
--   Let $H_n=\sum_{k=1}^n1/k$ and $S_N(z)=\sum_{n=1}^N z^{H_n}$ using principal complex powers. For every nonnegative integer $N$,
--
--   $$
--   \lvert S_N(z)\rvert\le N\quad(\lvert z\rvert=1),\qquad\lvert S_N(1)\rvert=N.
--   $$
-- source:
--   https://mathoverflow.net/questions/279602

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_279602 :
  let H (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k
  let S (N : ℕ) (z : ℂ) : ℂ := ∑ n ∈ Finset.Icc 1 N, z ^ (H n : ℂ)
  ∀ N : ℕ, (∀ z : ℂ, ‖z‖ = 1 → ‖S N z‖ ≤ N) ∧ ‖S N 1‖ = N := by sorry
end Sublemma.MO
