-- Prove2me | Theorems.hex_6c.hex_e3.Thm_RieszMF_Global_velocity_lipschitz
-- name    : RieszMF.Global.velocity_lipschitz
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:09:44.394187+00:00
-- url     : https://prove2.me/theorems/6ce3f7d1-088c-5f4e-a37e-c10dbd6bb04d
-- title:
--   (7.2): $u=\mathbb M\nabla\mathsf g*\mu$ is Lipschitz with constant $C\|\mu\|_{L^\infty}^{(s+2)/d}$
-- statement:
--   This is the bound (7.2) on the gradient of the velocity field, stated as a Lipschitz bound.
--
--   Let $d\ge3$, $0\le s<d-2$, let $\mathbb M$ be a real $d\times d$ matrix, and let $\mathsf g:\mathbb R^d\to\mathbb R$ satisfy assumption (iv): $\mathsf g\in C^\infty(\mathbb R^d\setminus\{0\})$ and $|\nabla^{\otimes k}\mathsf g(x)|\le C_k(|x|^{-s-k}+|\log|x||\mathbf 1_{s=k=0})$ for $x\neq0$. For a probability density $\mu\in L^\infty(\mathbb R^d)$ write the velocity field
--   $$u(x)=(\mathbb M\nabla\mathsf g*\mu)(x)=\int_{\mathbb R^d}\mu(y)\,\mathbb M\nabla\mathsf g(x-y)\,dy .$$
--   There is a constant $C\ge0$, depending only on $d,s,\mathbb M$ and the constants in (iv), such that for every such $\mu$ and all $x,x'\in\mathbb R^d$,
--   $$|u(x)-u(x')|\le C\,\|\mu\|_{L^\infty}^{\frac{s+2}{d}}\,|x-x'| .$$
--
--   Equivalently $\|\nabla u\|_{L^\infty}\le C\|\mu\|_{L^\infty}^{(s+2)/d}$, which is how (7.2) is written in the paper (using Remark 2.5 with $k=2$ and $\|\mu\|_{L^1}=1$). In the proof of Theorem 1.2 this bound controls the Lipschitz constant of $u^\kappa=\mathbb M\nabla\mathsf g*\mu^\kappa$ that enters the commutator estimate of Proposition 5.15, and together with the decay of $\|\mu^\kappa\|_{L^\infty}$ makes the Gronwall factor integrable in time.
--
--   **Formalization Note** The Lipschitz constant is given as `Real.toNNReal (C * supNorm μ ^ ((s + 2) / d))`; `velocity M g μ` is the Bochner integral defining $u$ in the definitions module.
-- source:
--   Rosenzweig–Serfaty, Global-in-time mean-field convergence for singular Riesz-type diffusive flows, arXiv:2108.09878v1, p. 36, display (7.2) (with Remark 2.5, p. 10)

import Mathlib
import Definitions.hex_bb.hex_56.Def_RieszMF_Global_Setting

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace RieszMF.Global

/-- (7.2) (p. 36), with Remark 2.5: for `d ≥ 3`, `0 ≤ s < d - 2` and `g` satisfying (iv), there
is `C ≥ 0` such that for every probability density `μ ∈ L^∞`, the velocity field
`u = 𝕄∇g ∗ μ` is Lipschitz with constant `C ‖μ‖_{L^∞}^{(s+2)/d}` (this is the bound
`‖∇u‖_{L^∞} ≤ C ‖μ‖_{L^∞}^{(s+2)/d}`). -/
theorem velocity_lipschitz :
    ∀ (d : ℕ) (s : ℝ), 3 ≤ d → 0 ≤ s → s < (d : ℝ) - 2 →
    ∀ (M : Matrix (Fin d) (Fin d) ℝ) (g : RieszMF.Linear.E d → ℝ), RieszMF.Linear.AssumpIV d s g →
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ μ : RieszMF.Linear.E d → ℝ, IsProbDensity μ →
      LipschitzWith (Real.toNNReal (C * supNorm μ ^ ((s + 2) / d))) (velocity M g μ) := by sorry

end RieszMF.Global
