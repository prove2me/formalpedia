-- Prove2me | Theorems.hex_65.hex_84.Thm_RobustTrust_lemma_9
-- name    : RobustTrust.lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:41:14.491714+00:00
-- url     : https://prove2.me/theorems/65844614-b701-5de2-b316-aeec464e11a4
-- title:
--   Lemma 9 — b₁ ≤ b₂ orders the solutions of Ψ = 0: μ̲₂ ≤ μ̲₁ and μ̄₂ ≤ μ̄₁
-- statement:
--   Fix a strictly positive continuous density $\tau$ on $[0,1]$ and $\alpha\in(1/2,1)$. For $i=1,2$ let $U_i$ be $C^2$ on $[0,1]$ with $U_i''>0$ on $(0,1)$, and let $(\underline\mu_i,\bar\mu_i)$ be the unique solution in $D=[0,\mu_0]\times[\mu_0,1]$ of $\Psi^i_1=\Psi^i_2=0$. If $b_1\le b_2$ on $\{0\le\underline\mu\le\bar\mu\le1\}$, then $\underline\mu_2\le\underline\mu_1$ and $\bar\mu_2\le\bar\mu_1$.
--
--   Differences from the source:
--   - reading: b(μ̲, μ̄) of (7), 0/0 at μ̲ = μ̄ → cutoffB V lo hi with value lo at lo = hi; reason: continuous extension b(μ, μ) = μ used by the paper at the diagonal (Appendix A.7, p. 64)
--   - generalization: U_i the indirect utilities of two Section 4 decision problems → any functions U_i, C² on [0, 1] with U_i'' > 0 on (0, 1); reason: the lemma uses U_i only through U_i'' in b_i and Ψ^i; indirect utilities in the Section 4 setting are such functions
--   - encoding: D and μ₀ of the proof of Proposition 1 → rectD (binPrior dens), μ₀ = ∫₀¹ x τ(x) dx; reason: Bayes-plausibility
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Lemma 9, pp. 65–66 (PDF 66–67)

import Mathlib
import Definitions.hex_17.hex_45.Def_RobustTrust_Binary
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

/-- Lemma 9 (arXiv:2602.09490v3, Lemma 9, pp. 65–66 (PDF 66–67)). Fix `α ∈ (1/2, 1)` and the
adviser's density `τ`. Consider two problems `U_i`, `i ∈ {1, 2}`, and let `(μ̲_i, μ̄_i) ∈ D` be
the unique solution in `D` of `Ψ^i_1(μ̲, μ̄, α) = 0`, `Ψ^i_2(μ̲, μ̄, α) = 0`, with `Ψ^i_1`, `Ψ^i_2`, `D`
as in the proof of Proposition 1 for each `U_i`. If `b₁(μ̲, μ̄) ≤ b₂(μ̲, μ̄)` for all `μ̲ ≤ μ̄`, then
`μ̲₂ ≤ μ̲₁` and `μ̄₂ ≤ μ̄₁`.

**Formalization Note.** Each `U_i` is any function with the Section 4 regularity (`C²` on
`[0, 1]`, `U_i'' > 0` on `(0, 1)`); the indirect utility of a Section 4 decision problem is one.
`D = [0, μ₀] × [μ₀, 1]` with `μ₀ = ∫_0^1 x τ(x) dx`. -/
theorem lemma_9 (dens : ℝ → ℝ) (hdc : ContinuousOn dens (Icc 0 1))
    (hdp : ∀ x ∈ Icc (0 : ℝ) 1, 0 < dens x) (hd1 : ∫ x in (0 : ℝ)..1, dens x = 1)
    (α : ℝ) (hα : α ∈ Ioo (1 / 2 : ℝ) 1) (U₁ U₂ : ℝ → ℝ)
    (hU₁ : ContDiffOn ℝ 2 U₁ (Icc 0 1)) (hU₁' : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < secondDeriv U₁ x)
    (hU₂ : ContDiffOn ℝ 2 U₂ (Icc 0 1)) (hU₂' : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < secondDeriv U₂ x)
    (lo₁ hi₁ lo₂ hi₂ : ℝ)
    (hs₁ : (lo₁, hi₁) ∈ rectD (binPrior dens) ∧ psi1 (secondDeriv U₁) dens α lo₁ hi₁ = 0 ∧
      psi2 (secondDeriv U₁) dens α lo₁ hi₁ = 0)
    (hu₁ : ∀ p ∈ rectD (binPrior dens), psi1 (secondDeriv U₁) dens α p.1 p.2 = 0 →
      psi2 (secondDeriv U₁) dens α p.1 p.2 = 0 → p = (lo₁, hi₁))
    (hs₂ : (lo₂, hi₂) ∈ rectD (binPrior dens) ∧ psi1 (secondDeriv U₂) dens α lo₂ hi₂ = 0 ∧
      psi2 (secondDeriv U₂) dens α lo₂ hi₂ = 0)
    (hu₂ : ∀ p ∈ rectD (binPrior dens), psi1 (secondDeriv U₂) dens α p.1 p.2 = 0 →
      psi2 (secondDeriv U₂) dens α p.1 p.2 = 0 → p = (lo₂, hi₂))
    (hb : ∀ lo hi : ℝ, 0 ≤ lo → lo ≤ hi → hi ≤ 1 →
      cutoffB (secondDeriv U₁) lo hi ≤ cutoffB (secondDeriv U₂) lo hi) :
    lo₂ ≤ lo₁ ∧ hi₂ ≤ hi₁ := by sorry

end RobustTrust
