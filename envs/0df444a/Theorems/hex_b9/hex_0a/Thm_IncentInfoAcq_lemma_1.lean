-- Prove2me | Theorems.hex_b9.hex_0a.Thm_IncentInfoAcq_lemma_1
-- name    : IncentInfoAcq.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:30.237474+00:00
-- url     : https://prove2.me/theorems/b90a53ab-a401-5a04-aecd-ac345ac629c3
-- title:
--   Lemma 1 — $\partial\ln\varphi(\lambda x)/\partial\ln\lambda=-\eta(\lambda x)$; the likelihood ratio increases in $\lambda$ iff $\eta(\lambda x_1)\le\eta(\lambda x_2)$
-- statement:
--   $\partial[\ln\varphi(\lambda x)]/\partial\ln\lambda = -\eta(\lambda x)$ for $\lambda > 0$, $x \ge 0$ with $\varphi(\lambda x) > 0$. In particular, for $0 \le x_1 \le x_2$: the $\lambda$-derivative of $\phi(x_1;0,\lambda)/\phi(x_2;0,\lambda)$ is nonnegative iff $\eta(\lambda x_1) \le \eta(\lambda x_2)$, and the ratio is increasing on an interval $[a,b] \subset (0,\infty)$ iff $\eta(\mu x_1) \le \eta(\mu x_2)$ for all $\mu \in [a,b]$ (on precisions where $\varphi(\mu x_2) > 0$).
--
--   Differences from the source:
--   - encoding: φ(x1; 0, λ)/φ(x2; 0, λ) and ln ϕ(λx) for all λ → stated where ϕ(λx2) > 0 (then ϕ(λx1) > 0); reason: the ratio and the logarithm are undefined off the positive support; this excludes only undefined cases
--   - reading: the ratio 'increases in λ' ⇔ η(λx1) ≤ η(λx2) → both the pointwise form (sign of the λ-derivative at λ) and the interval form (monotone on [a, b] iff the inequality holds on [a, b]); reason: the printed equivalence is pointwise in λ; its monotonicity reading is the interval form
--   - encoding: η(x) = −xϕ′(x)/ϕ(x) for x > 0, η(x) = +∞ where ϕ(x) = 0 (Definition 1) → eta ϕ : ℝ → EReal, ⊤ where ϕ = 0, so η(0) = 0; reason: extended-real values as in Definition 1; η(0) = 0 is Appendix D's convention (p. 58) and the formula's value since ϕ(0) > 0
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, Lemma 1, p. 12; proof pp. 40–41

import Mathlib
import Definitions.hex_2b.hex_8f.Def_IncentInfoAcq_SignalDensity
import Definitions.hex_58.hex_7d.Def_IncentInfoAcq_Elasticity

namespace IncentInfoAcq

/-- **Lemma 1** (arXiv:2410.13978v5, p. 12). `∂[ln ϕ(λx)]/∂ ln λ = −η(λx)`; in particular, for
`0 ≤ x₁ ≤ x₂`, `φ(x₁; 0, λ)/φ(x₂; 0, λ)` increases in `λ` iff `η(λx₁) ≤ η(λx₂)`.

(a) the log-derivative identity at every `λ > 0` and `x ≥ 0` with `ϕ(λx) > 0`, where `η` is finite;
(b) pointwise: the `λ`-derivative of the likelihood ratio is `≥ 0` iff `η(λx₁) ≤ η(λx₂)`;
(c) on intervals: the ratio is monotone on `[a, b] ⊆ (0, ∞)` iff `η(μx₁) ≤ η(μx₂)` for all
`μ ∈ [a, b]`.

**Formalization Note** The ratio and the logarithm are stated where `ϕ(λx₂) > 0` (then also
`ϕ(λx₁) > 0`); for `x₁ = 0`, `η(0) = 0` (Appendix D convention). -/
theorem lemma_1 (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) :
    (∀ x lam : ℝ, 0 ≤ x → 0 < lam → 0 < ϕ (lam * x) →
      HasDerivAt (fun u => Real.log (ϕ (Real.exp u * x))) (-etaReal ϕ (lam * x)) (Real.log lam) ∧
        eta ϕ (lam * x) = ((etaReal ϕ (lam * x) : ℝ) : EReal)) ∧
    (∀ x1 x2 lam : ℝ, 0 ≤ x1 → x1 ≤ x2 → 0 < lam → 0 < ϕ (lam * x2) →
      ∃ D : ℝ, HasDerivAt (fun μ => sigDens ϕ x1 0 μ / sigDens ϕ x2 0 μ) D lam ∧
        (0 ≤ D ↔ eta ϕ (lam * x1) ≤ eta ϕ (lam * x2))) ∧
    (∀ x1 x2 a b : ℝ, 0 ≤ x1 → x1 ≤ x2 → 0 < a → a < b → (∀ μ ∈ Set.Icc a b, 0 < ϕ (μ * x2)) →
      (MonotoneOn (fun μ => sigDens ϕ x1 0 μ / sigDens ϕ x2 0 μ) (Set.Icc a b) ↔
        ∀ μ ∈ Set.Icc a b, eta ϕ (μ * x1) ≤ eta ϕ (μ * x2))) := by sorry

end IncentInfoAcq
