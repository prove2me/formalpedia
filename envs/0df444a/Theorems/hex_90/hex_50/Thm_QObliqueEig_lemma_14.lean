-- Prove2me | Theorems.hex_90.hex_50.Thm_QObliqueEig_lemma_14
-- name    : QObliqueEig.lemma_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:43.321794+00:00
-- url     : https://prove2.me/theorems/90504305-8c24-556f-b4d0-935222455352
-- title:
--   Lemma 14 — change of variables: the Riesz projector over C equals the unit-circle Riesz projector of f(A)
-- statement:
--   Let $A$ be a square matrix, $\mathrm{Spec}_{\rm in}\subseteq\mathrm{Spec}(A)$, $\gamma$ a closed curve disjoint from $\mathrm{Spec}(A)$ with winding number $1$ about $\mathrm{Spec}_{\rm in}$ and $0$ about $\mathrm{Spec}_{\rm out}=\mathrm{Spec}(A)\setminus\mathrm{Spec}_{\rm in}$, $\mathcal S_{\rm in}$, $\mathcal S_{\rm out}$ disjoint open sets covering $\mathrm{Spec}_{\rm in}$ and $\mathrm{Spec}_{\rm out}$, and $f$ analytic on $\mathcal S_{\rm in}\cup\mathcal S_{\rm out}$ with $|f|<1$ on $\mathcal S_{\rm in}$ and $|f|>1$ on $\mathcal S_{\rm out}$. Then $f(A)$ has no eigenvalue on the unit circle and $\frac1{2\pi i}\int_\gamma(wI-A)^{-1}dw=\frac1{2\pi i}\oint_{|z|=1}(zI-f(A))^{-1}dz$ (97).
--
--   Differences from the source:
--   - generalization: a closed curve C traversed counterclockwise (regularity left implicit, piecewise smooth) → a closed curve γ : [0,1] → ℂ that is Lipschitz on [0,1] (IsLoop); reason: every piecewise C¹ closed curve is Lipschitz, so the statement specializes to the source; Cauchy theory holds for rectifiable curves
--   - reading: C encloses Spec_in(A) and excludes Spec_out(A) → winding number 1 about every point of Spec_in and 0 about every point of Spec_out = Spec(A) \ Spec_in, γ avoiding Spec(A); reason: the proof of Lemma 1 (36) uses exactly these winding numbers ("for k = 0 the integral is the winding number of C about λ")
--   - encoding: g(B) for g analytic on a neighbourhood of K → holomorphic functional calculus by Hermite interpolation (holCalc/matFun/endFun); reason: for g analytic on an open set containing the spectrum this is the Riesz–Dunford value g(B) of p. 11 and p. 31
--   - encoding: the right side of (97) is written without comment → conjunct NoUnitEig (matFun f A); reason: makes the unit-circle resolvent integral of f(A) genuine; it follows from the hypotheses by the spectral mapping theorem
-- source:
--   arXiv:2609.40254v1, Lemma 14, p. 31

import Mathlib
import Definitions.hex_78.hex_9d.Def_QObliqueEig_Core

set_option autoImplicit false

open scoped Matrix

namespace QObliqueEig

/-- **Lemma 14** (Change of variables; arXiv:2609.40254v1, p. 31). Let `A` be a square matrix with
spectrum split into `Spec_in(A)` and `Spec_out(A) = Spec(A) \ Spec_in(A)`, and `γ` a closed curve
disjoint from `Spec(A)` enclosing `Spec_in(A)` (winding number `1`) but not `Spec_out(A)` (winding
number `0`). Let `S_in`, `S_out` be disjoint open sets covering `Spec_in(A)` and `Spec_out(A)`, and
`f` analytic on `S_in ∪ S_out` with `|f| < 1` on `S_in` and `|f| > 1` on `S_out` (96). Then `f(A)`
(holomorphic functional calculus) has no eigenvalue on the unit circle and (97):
`(1/2πi)∮_γ (wI − A)⁻¹ dw = (1/2πi)∮_{|z|=1} (zI − f(A))⁻¹ dz`. -/
theorem lemma_14 {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (Sin : Set ℂ)
    (hSin : Sin ⊆ spectrum ℂ A) (γ : ℝ → ℂ) (hγ : IsLoop γ)
    (havoid : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∉ spectrum ℂ A)
    (hin : ∀ μ ∈ Sin, windingNumber γ μ = 1)
    (hout : ∀ μ ∈ spectrum ℂ A \ Sin, windingNumber γ μ = 0)
    (Uin Uout : Set ℂ) (hUin : IsOpen Uin) (hUout : IsOpen Uout) (hdisj : Disjoint Uin Uout)
    (hcovin : Sin ⊆ Uin) (hcovout : spectrum ℂ A \ Sin ⊆ Uout) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Uin ∪ Uout)) (hfin : ∀ w ∈ Uin, ‖f w‖ < 1)
    (hfout : ∀ w ∈ Uout, 1 < ‖f w‖) :
    NoUnitEig (matFun f A) ∧ rieszCurve γ A = rieszCircle (matFun f A) := by sorry

end QObliqueEig
