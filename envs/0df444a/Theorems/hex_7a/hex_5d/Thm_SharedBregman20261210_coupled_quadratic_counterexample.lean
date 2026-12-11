-- Prove2me | Theorems.hex_7a.hex_5d.Thm_SharedBregman20261210_coupled_quadratic_counterexample
-- name    : SharedBregman20261210.coupled_quadratic_counterexample
-- status  : Proved
-- author  : @Somehow
-- created : 2026-12-10T21:11:49.33377+00:00
-- url     : https://prove2.me/theorems/7a5ddc0a-87f6-510b-944f-97167ee6dd5b
-- title:
--   A coupled quadratic Bregman instance breaks the exact finite-horizon power law
-- statement:
--   Take a two-dimensional convex quadratic loss with Hessian
--   $A=\bigl(\begin{smallmatrix}1&4/5\\4/5&1\end{smallmatrix}\bigr)$ and a quadratic penalty
--   with Hessian $B=\operatorname{diag}(1,4)$. Use Euclidean geometry, unit inverse stepsize,
--   and allow arbitrary linear tilts and initial states with nonzero objective gradient.
--   The exact worst-case squared gradient ratio is $4/25$ after one step and $64/15625$
--   after two steps. The two-step value is strictly smaller than the square of the
--   one-step value. Both greatest values are attained.
-- source:
--   Exact Minimax Geometry and Stepsize Design for Scalar Bregman Proximal Gradient, v7 (10 December 2026). Contribution 1, counterexample for coupled Hessians. Author's November 12 generalization proof notes, Section 4 (Explicit boundaries of the extension), Nonseparable dimensions do not preserve the exact power law.

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Bounds.Basic

theorem SharedBregman20261210.coupled_quadratic_counterexample :
    let energy : ℝ × ℝ → ℝ := fun x => x.1^2 + x.2^2
    let gradient : (ℝ × ℝ) → (ℝ × ℝ) → ℝ × ℝ := fun tilt x =>
      (2*x.1 + (4/5)*x.2 + tilt.1, (4/5)*x.1 + 5*x.2 + tilt.2)
    let step : (ℝ × ℝ) → (ℝ × ℝ) → ℝ × ℝ := fun tilt x =>
      ((-(4/5)*x.2 - tilt.1)/2, (-(4/5)*x.1 - tilt.2)/5)
    let rate : ℕ → Set ℝ := fun n =>
      {r | ∃ tilt x : ℝ × ℝ, 0 < energy (gradient tilt x) ∧
        r = energy (gradient tilt ((step tilt)^[n] x)) / energy (gradient tilt x)}
    IsGreatest (rate 1) (4/25) ∧ IsGreatest (rate 2) (64/15625) ∧
      (64/15625 : ℝ) < (4/25)^2 := by sorry
