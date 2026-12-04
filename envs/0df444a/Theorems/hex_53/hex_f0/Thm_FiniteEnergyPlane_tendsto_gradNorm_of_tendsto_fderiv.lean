-- Prove2me | Theorems.hex_53.hex_f0.Thm_FiniteEnergyPlane_tendsto_gradNorm_of_tendsto_fderiv
-- name    : FiniteEnergyPlane.tendsto_gradNorm_of_tendsto_fderiv
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T13:25:34.066087+00:00
-- url     : https://prove2.me/theorems/53f05c25-26f8-5d5a-a800-f0a89451cf57
-- title:
--   The gradient size of maps into the symplectization is continuous under pointwise C^1 convergence
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^{2n+2}$ be a strictly star-shaped level. For a map $f:\mathbb{C}\to\mathbb{R}^{2n+2}$ write $|\nabla f|(z)=\|D(a\circ f)(z)\|+\|D(\operatorname{pr}\circ f)(z)\|$, where $a$ is the $\mathbb{R}$-coordinate of the symplectization $\mathbb{R}^{2n+2}\setminus\{0\}=\mathbb{R}\times S$ and $\operatorname{pr}$ the radial projection onto $S$.
--
--   Let $z\in\mathbb{C}$ and let $f_k,w:\mathbb{C}\to\mathbb{R}^{2n+2}$ be such that $w$ is differentiable at $z$ with $w(z)\neq0$, $f_k$ is differentiable at $z$ for all large $k$, and
--   $$f_k(z)\to w(z),\qquad Df_k(z)\to Dw(z)\qquad(k\to\infty).$$
--   Then $|\nabla f_k|(z)\to|\nabla w|(z)$.
--
--   Role: passes pointwise gradient bounds of pseudoholomorphic maps to their $C^1$ limits.
--
--   **Formalization Note** $|\nabla f|(z)$ is `gradNorm H f z`; derivatives are `fderiv ℝ`, and "for all large $k$" is `∀ᶠ k in atTop`.
-- source:
--   Toward H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Section 3.3, proof of Theorem 32

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- The gradient size `|∇f| = ‖D(a ∘ f)‖ + ‖D(pr ∘ f)‖` is continuous under pointwise `C¹`
convergence at a point where the limit does not vanish: if `f k z → w z ≠ 0` and
`Df k (z) → Dw (z)`, with `f k` (for large `k`) and `w` differentiable at `z`, then
`|∇f k|(z) → |∇w|(z)`. -/
theorem tendsto_gradNorm_of_tendsto_fderiv {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (f : ℕ → ℂ → V n) (w : ℂ → V n) (z : ℂ)
    (hf : ∀ᶠ k in atTop, DifferentiableAt ℝ (f k) z)
    (hw : DifferentiableAt ℝ w z) (hw₀ : w z ≠ 0)
    (hlim : Tendsto (fun k => f k z) atTop (𝓝 (w z)))
    (hdlim : Tendsto (fun k => fderiv ℝ (f k) z) atTop (𝓝 (fderiv ℝ w z))) :
    Tendsto (fun k => gradNorm H (f k) z) atTop (𝓝 (gradNorm H w z)) := by
  sorry

end FiniteEnergyPlane
