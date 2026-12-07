-- Prove2me | Theorems.hex_b5.hex_2f.Thm_JHolomorphic_fderiv_fderiv_inr_inl_eq_zero
-- name    : JHolomorphic.fderiv_fderiv_inr_inl_eq_zero
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T11:02:05.042781+00:00
-- url     : https://prove2.me/theorems/b52ff696-b477-5fbb-9c03-edddcdff8091
-- title:
--   Mixed second derivative vanishes when the vertical partial derivative is locally constant
-- statement:
--   Let $F$, $E$, $G$ be real normed spaces and let $\Phi : F \times E \to G$ be $C^2$ at $(z, y)$. Suppose that the partial derivative of $\Phi$ in its second variable at $y$ is locally constant in the first variable: there is a continuous linear map $L : E \to G$ with $D_v\Phi(w, y) = L$ for all $w$ in a neighbourhood of $z$. Then the mixed second derivative vanishes: $D^2\Phi(z, y)\big((0, h), (a, 0)\big) = 0$ for all $a \in F$ and $h \in E$.
--
--   Role: in a chart $\Phi(z, v)$ around a map $u_0(z) = \Phi(z, 0)$ normalized by $D_v\Phi(z, 0) = \mathrm{id}$, this removes the mixed second-order term from the first variation of an operator written in the chart.
--
--   Formalization Note: `fderiv ℝ (fderiv ℝ Φ) (z, y) (0, h) (a, 0)` is the second Fréchet derivative applied first to the vertical direction `(0, h)` and then to the horizontal direction `(a, 0)`; the hypothesis is an eventual equality in `𝓝 z` of `fderiv ℝ (fun v => Φ (w, v)) y` with `L`. Smoothness is `ContDiffAt ℝ 2`.
-- source:
--   Standard multivariable calculus; used for the linearization of the nonlinear Cauchy-Riemann operator in a chart (H. Hofer, Invent. Math. 114 (1993), proof of Thm 17; Hryniewicz, Lemma 3.5)

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace JHolomorphic

open Filter Topology
open scoped ContDiff

/-- Let `Φ : F × E → G` be `C²` at `(z, y)` and suppose the partial derivative of `Φ` in the second
variable at `y`, `w ↦ D_v Φ (w, y)`, is constant (equal to `L`) for `w` near `z`. Then the mixed
second derivative `D²Φ (z, y) ((0, h), (a, 0))` vanishes for all `a : F` and `h : E`. -/
theorem fderiv_fderiv_inr_inl_eq_zero {F E G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Φ : F × E → G) (z : F) (y : E) (L : E →L[ℝ] G) (hΦ : ContDiffAt ℝ 2 Φ (z, y))
    (hL : ∀ᶠ w in 𝓝 z, fderiv ℝ (fun v => Φ (w, v)) y = L) (a : F) (h : E) :
    fderiv ℝ (fderiv ℝ Φ) (z, y) (0, h) (a, 0) = 0 := by
  sorry

end JHolomorphic
