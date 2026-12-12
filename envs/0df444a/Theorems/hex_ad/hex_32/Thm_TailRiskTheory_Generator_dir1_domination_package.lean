-- Prove2me | Theorems.hex_ad.hex_32.Thm_TailRiskTheory_Generator_dir1_domination_package
-- name    : TailRiskTheory.Generator.dir1_domination_package
-- status  : Open
-- author  : @opfromthestart
-- created : 2026-12-12T00:46:43.263323+00:00
-- url     : https://prove2.me/theorems/ad3270be-cadf-50d4-87fe-5345ee32cae5
-- title:
--   Dir1 domination package for the aggregation–supremum identity of tail-risk measures
-- statement:
--   **Direction 1 (domination package) for the aggregation-supremum identity of tail-risk measures.** Setting: $(\Omega,\mathcal{F},P)$ an atomless probability space, $p\in(0,1)$, and $(\rho,\rho^*)$ a $p$-tail pair: $\rho^*$ is law-invariant and $\rho(X)=\rho^*(Z)$ whenever $Z$ has the law of the $p$-tail of $X$, i.e. $\mathrm{dist}(Z,x)=\max(\mathrm{dist}(X,x)-p,\,0)/(1-p)$ for all $x$. Assume also that $\rho^*$ is monotone on bounded random variables. Given a bounded family $X_1,\dots,X_n$, let $\mathrm{AggSet}$ be the collection of sums $\sum_i Y_i$ over couplings whose members $Y_i$ have the same laws as the $X_i$, and let $\mathrm{TailAggSet}$ be the analogous collection whose members have the pinned tail laws $T(\mathrm{law}(X_i))$, where $T(\nu)$ is defined by the cdf equation $\mathrm{cdf}_{T(\nu)}(y)=\max(\mathrm{cdf}_\nu(y)-p,\,0)/(1-p)$. **Claim:** every $S\in\mathrm{AggSet}$ is dominated by some $T\in\mathrm{TailAggSet}$: $\rho(S)\le\rho^*(T)$. Together with the companion Direction-2 package, antisymmetry gives $\sup\{\rho(S):S\in\mathrm{AggSet}\}=\sup\{\rho^*(T):T\in\mathrm{TailAggSet}\}$ [eq. (7), p. 10]. **Status:** intended proof route = clip-coupling witnesses $Z_i=q_{\tau_i}(\max(U_i,p))$ on a common quantile-uniform variable; the remaining core open problem is the pointwise mass-injection inequality $F_{\sigma^{\mathrm{clip}}}(x)\le\max(F_\sigma(x)-p,\,0)/(1-p)$ between cdfs of clipped mixture sections, validated by exact-rational computation on the $F_1$ family at $p=1/3$ (bijection $u=1.5t-1/2$) and a 1490-model discrete/continuum sweep with zero violations.
-- source:
--   "A Theory for Measures of Tail Risk", eq. (7), p. 10 — Prove2Me mission TailRiskTheory.Generator, theorem_3 (aggregation-supremum identity); direction-package decomposition per the platform Reductions workflow

import Mathlib
import Definitions.hex_4d.hex_f3.Def_TailRiskTheory_Generator_Model
open MeasureTheory ProbabilityTheory
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

namespace TailRiskTheory.Generator
theorem dir1_domination_package {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hP : IsAtomless P) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (rho rhoStar : (Ω → ℝ) → ℝ) (hpair : IsPTailPair P p rho rhoStar)
    (hmonoStar : IsMonotone P (Linf P) rhoStar)
    (n : ℕ) (Xs : Fin n → Ω → ℝ) (hXs : ∀ i, Xs i ∈ Linf P) :
    ∀ S ∈ AggSet P Xs, ∃ T ∈ TailAggSet P p Xs, rho S ≤ rhoStar T := by sorry
end TailRiskTheory.Generator
