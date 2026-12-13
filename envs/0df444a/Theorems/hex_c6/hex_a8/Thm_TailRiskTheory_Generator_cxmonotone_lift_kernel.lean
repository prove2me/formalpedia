-- Prove2me | Theorems.hex_c6.hex_a8.Thm_TailRiskTheory_Generator_cxmonotone_lift_kernel
-- name    : TailRiskTheory.Generator.cxmonotone_lift_kernel
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-12T01:43:11.339042+00:00
-- url     : https://prove2.me/theorems/c6a8a496-d800-5fa7-bef0-eadb4352c365
-- title:
--   Convex-order-preserving tail-lift existence principle for p-tail pairs (theorem 1(ii) reduction child; cx-monotonicity route)
-- statement:
--   **Convex-order-preserving tail-lift principle — child of Theorem 1(ii), p. 9 (third conjunct, cx-monotonicity).** Setting: atomless probability space, $p\in(0,1)$; `CxOrder P A B` is the published convex order on $L^\infty$: both integrable and $\mathbb{E}[f(A)]\le\mathbb{E}[f(B)]$ for every convex $f$ with both expectations defined [(A2)/Definition A.2, p. 18]; `IsPTailOf P p X A` means $X$ realizes the $p$-tail law of $A$ [Eq. (2), p. 6]. **Claim:** whenever $A\preceq_{cx}B$ in $L^\infty(P)$, there exist tail-lifts $X_p\rightsquigarrow A$ and $Y_p\rightsquigarrow B$ that themselves satisfy $X_p\preceq_{cx}Y_p$. This is exactly the intended proof route for the cx-monotonicity direction of Theorem 1(ii): through the pair axiom $\rho^*(A)=\rho(X_p)$ and $\rho^*(B)=\rho(Y_p)$, so cx-monotonicity of $\rho$ transfers to $\rho^*$. **Status/route.** Rated PROMISING (best expected value among the three conjunct routes): candidate construction = fiber parametrization with common-bottom placement ($c\le \min \operatorname{essInf}$) plus the quantile-integral convex-order criterion ($\int_0^t q$-dominance with equal means); the atomic worst case was hand-verified. The statement is independent of any risk-measure functional — pure order/law geometry — hence maximally reusable. OPEN.
-- source:
--   "A Theory for Measures of Tail Risk", Theorem 1(ii), p. 9 — Prove2Me mission TailRiskTheory.Generator, theorem_1_ii (id 73f3bcba-87c4-42b9-98a1-1ad9cbcbd73d); cx-lift principle per strategy work-package WP-1, platform Reductions workflow

import Mathlib
import Definitions.hex_4d.hex_f3.Def_TailRiskTheory_Generator_Model
open MeasureTheory ProbabilityTheory
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

namespace TailRiskTheory.Generator

theorem cxmonotone_lift_kernel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hP : IsAtomless P) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (A B : Ω → ℝ) (hA : A ∈ Linf P) (hB : B ∈ Linf P) (hcx : CxOrder P A B) :
    ∃ (Xp Yp : Ω → ℝ), Xp ∈ Linf P ∧ Yp ∈ Linf P ∧
      IsPTailOf P p Xp A ∧ IsPTailOf P p Yp B ∧ CxOrder P Xp Yp := by sorry

end TailRiskTheory.Generator
