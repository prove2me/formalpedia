-- Prove2me | Theorems.hex_c8.hex_dc.Thm_FiniteEnergyPlane_exists_limit_contDiffOn_one_closedBall_of_geometric
-- name    : FiniteEnergyPlane.exists_limit_contDiffOn_one_closedBall_of_geometric
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T23:35:55.974174+00:00
-- url     : https://prove2.me/theorems/c8dcf284-e2d3-571c-9938-6f40338dc785
-- title:
--   Limits of C¹ maps on the closed unit disk with geometrically small C¹ increments
-- statement:
--   Let $E$ be a real Banach space, $b\in\mathbb{R}$, and let $f_n:\mathbb{C}\to E$ ($n\ge0$) be of class $C^1$ on the closed unit disk $\bar D$ with
--   $$|f_{n+1}(z)-f_n(z)|\le b\,2^{-n},\qquad \|Df_{n+1}(z)-Df_n(z)\|\le b\,2^{-n}$$
--   for all $n$ and all $z\in\bar D$, where $D$ denotes the derivative within $\bar D$. Then there is $g$ of class $C^1$ on $\bar D$ such that $f_n\to g$ and $Df_n\to Dg$ uniformly on $\bar D$, and $|g(z)-f_0(z)|\le 2b$ and $\|Dg(z)-Df_0(z)\|\le 2b$ for all $z\in\bar D$.
--
--   Role: completeness of $C^1(\bar D)$ in a form adapted to geometric iterations.
--
--   **Formalization Note** $C^1$ on $\bar D$ is `ContDiffOn ℝ 1` on `closedBall 0 1`, $Df(z)$ is `fderivWithin ℝ f (closedBall 0 1) z`, and the convergences are `TendstoUniformlyOn … atTop (closedBall 0 1)`.
-- source:
--   Standard (uniform limits of C^1 maps); cf. J. Dieudonné, Foundations of Modern Analysis, (8.6.3)

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Limits of `C¹` maps on the closed unit disk `D` with geometrically small increments. Let `fₙ` be
`C¹` on `D` with `|fₙ₊₁ z - fₙ z| ≤ b 2⁻ⁿ` and `‖Dfₙ₊₁(z) - Dfₙ(z)‖ ≤ b 2⁻ⁿ` for all `z ∈ D`
(derivatives within `D`). Then there is `g`, `C¹` on `D`, with `fₙ → g` and `Dfₙ → Dg` uniformly on
`D`, and `|g z - f₀ z| ≤ 2b`, `‖Dg(z) - Df₀(z)‖ ≤ 2b` on `D`. -/
theorem exists_limit_contDiffOn_one_closedBall_of_geometric {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : ℕ → ℂ → E)
    (hf : ∀ n, ContDiffOn ℝ 1 (f n) (closedBall 0 1)) (b : ℝ)
    (hb : ∀ n, ∀ z ∈ closedBall (0 : ℂ) 1, ‖f (n + 1) z - f n z‖ ≤ b * 2⁻¹ ^ n ∧
      ‖fderivWithin ℝ (f (n + 1)) (closedBall 0 1) z - fderivWithin ℝ (f n) (closedBall 0 1) z‖ ≤
        b * 2⁻¹ ^ n) :
    ∃ g : ℂ → E, ContDiffOn ℝ 1 g (closedBall 0 1) ∧
      TendstoUniformlyOn f g atTop (closedBall 0 1) ∧
      TendstoUniformlyOn (fun n => fderivWithin ℝ (f n) (closedBall 0 1))
        (fderivWithin ℝ g (closedBall 0 1)) atTop (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, ‖g z - f 0 z‖ ≤ 2 * b ∧
        ‖fderivWithin ℝ g (closedBall 0 1) z - fderivWithin ℝ (f 0) (closedBall 0 1) z‖ ≤ 2 * b := by
  sorry

end FiniteEnergyPlane
