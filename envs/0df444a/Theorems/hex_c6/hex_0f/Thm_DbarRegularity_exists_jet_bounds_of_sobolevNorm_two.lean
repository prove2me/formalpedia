-- Prove2me | Theorems.hex_c6.hex_0f.Thm_DbarRegularity_exists_jet_bounds_of_sobolevNorm_two
-- name    : DbarRegularity.exists_jet_bounds_of_sobolevNorm_two
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T23:49:59.876126+00:00
-- url     : https://prove2.me/theorems/c60f1968-14d2-5d81-9b86-d230555779d8
-- title:
--   Sup bounds for a map and its derivative by the W^{2,p} norm on the unit disk, p > 2
-- statement:
--   Let $E$ be a finite-dimensional real normed space and $2<p<\infty$; $\|\varphi\|_{W^{k,p}(D)}=\sum_{j\le k}\|D^j\varphi\|_{L^p(D)}$ denotes the Sobolev norm on the open unit disk $D$, computed with the Fréchet derivatives of $\varphi$. There is a constant $C$ such that every $\varphi:\mathbb{C}\to E$ that is $C^2$ on the closed unit disk $\bar D$ satisfies
--   $$\sup_{z\in\bar D}\|\varphi(z)\|\le C\|\varphi\|_{W^{2,p}(D)},\qquad \sup_{z\in D}\|D\varphi(z)\|\le C\|\varphi\|_{W^{2,p}(D)},$$
--   and the $1$-jet $j\varphi(z)=(\varphi(z),D\varphi(z))$ satisfies $\|D(j\varphi)\|_{L^p(D)}\le C\|\varphi\|_{W^{2,p}(D)}$.
--
--   Role: one of the inputs of `FiniteEnergyPlane.exists_dbarJ_chart_residual_estimates` (estimates for the Cauchy–Riemann operator of $\tilde J$ in a chart around an embedded holomorphic disk); it bounds the $1$-jets of the sections in uniform norm.
--
--   **Formalization Note**: the norm is `DbarRegularity.sobolevNorm 2 p (ball 0 1)` (values in `ℝ≥0∞`, with Fréchet derivatives `iteratedFDeriv`); $C^2$ on $\bar D$ is `ContDiffOn ℝ 2 φ (closedBall 0 1)`, $D\varphi(z)$ is `fderiv ℝ φ z`, and the $L^p(D)$ norm is `eLpNorm · p (volume.restrict (ball 0 1))`. The bounds are stated as `ENNReal.ofReal ‖·‖ ≤ C * ‖φ‖_{W^{2,p}}` and $p$ is in `ℝ≥0∞` with `2 < p < ⊤`.
-- source:
--   Standard; cf. R. A. Adams, J. J. F. Fournier, Sobolev Spaces, 2nd ed., Academic Press 2003, Theorem 4.12; D. McDuff, D. Salamon, J-holomorphic Curves and Symplectic Topology, 2nd ed., AMS 2012, Appendix B

import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod

namespace DbarRegularity

open MeasureTheory Metric
open scoped ENNReal NNReal

/-- For `2 < p < ∞` and a finite-dimensional real normed space `E`, there is a constant `C` such that every
`φ : ℂ → E` that is `C²` on the closed unit disk `D̄` satisfies, with `‖φ‖ = ‖φ‖_{W^{2,p}(D)}`:
`‖φ(z)‖ ≤ C ‖φ‖` for `z ∈ D̄`, `‖Dφ(z)‖ ≤ C ‖φ‖` for `z` in the open disk `D`, and the `L^p(D)` norm of the
derivative of the `1`-jet `z ↦ (φ z, Dφ z)` is at most `C ‖φ‖`. -/
theorem exists_jet_bounds_of_sobolevNorm_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ φ : ℂ → E, ContDiffOn ℝ 2 φ (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, ENNReal.ofReal ‖φ z‖ ≤ C * sobolevNorm 2 p (ball 0 1) φ) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ENNReal.ofReal ‖fderiv ℝ φ z‖ ≤ C * sobolevNorm 2 p (ball 0 1) φ) ∧
      eLpNorm (fun z => fderiv ℝ (fun w => (φ w, fderiv ℝ φ w)) z) p (volume.restrict (ball 0 1)) ≤
        C * sobolevNorm 2 p (ball 0 1) φ := by
  sorry

end DbarRegularity
