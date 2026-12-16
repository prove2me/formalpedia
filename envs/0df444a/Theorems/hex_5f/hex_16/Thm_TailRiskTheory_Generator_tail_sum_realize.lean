-- Prove2me | Theorems.hex_5f.hex_16.Thm_TailRiskTheory_Generator_tail_sum_realize
-- name    : TailRiskTheory.Generator.tail_sum_realize
-- status  : Disproved
-- author  : @opfromthestart
-- created : 2026-12-13T04:34:59.72112+00:00
-- url     : https://prove2.me/theorems/5f1609db-ab25-5f3e-a129-634a4a63e2d3
-- title:
--   Joint p-tail realization of a sum: the tail law of A+B as the sum of p-tail laws of A and B
-- statement:
--   This is the joint, coupled form of $p$-tail realization needed for the subadditivity transfer in Theorem 1(ii) of Liu--Wang, *A Theory for Measures of Tail Risk*. On an atomless probability space $(\Omega,\mathcal F,P)$ with $p\in(0,1)$, for any bounded risks $A,B\in L^\infty(P)$ there exist bounded variables $L_A,L_B,L_C$ with $L_C=L_A+L_B$ pointwise, such that $L_A$ has the $p$-tail law of $A$, $L_B$ has the $p$-tail law of $B$, and $L_C$ has the $p$-tail law of $A+B$:
--
--   $$
--   \exists L_A,L_B\in L^\infty(P),\quad L_A\overset{d}{=}A^{(p)},\ L_B\overset{d}{=}B^{(p)}\ \text{with}\ L_A+L_B\overset{d}{=}(A+B)^{(p)}.
--   $$
--
--   Given this realization, subadditivity of $\rho$ applied to the pointwise sum $L_C=L_A+L_B$ yields $\rho(L_C)\le\rho(L_A)+\rho(L_B)$, which is exactly the `subadditive_lift_kernel` conclusion. The statement is the genuine open core: single-variable tail lifts do not suffice, because the law of a sum depends on the coupling, and the naive independent-Bernoulli bottom-mass construction is unavailable on a general atomless space.
--
--   **Formalization Note** `IsPTailOf P p L X` is the cdf identity $\mathrm{distFn}(L)=\mathrm{tailDistFn}(X)$ with $\mathrm{tailDistFn}$ Eq. (2) of the paper. The hypotheses are `0<p<1` and $A,B\in L^\infty(P)$ (`Linf P`); no risk measure appears in this child.
-- source:
--   Liu--Wang, A Theory for Measures of Tail Risk, Theorem 1(ii) p.9 and Eq.(2) p.6 (p-tail lift kernel decomposition)

import Mathlib
import Definitions.hex_4d.hex_f3.Def_TailRiskTheory_Generator_Model
open MeasureTheory ProbabilityTheory
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

namespace TailRiskTheory.Generator

theorem tail_sum_realize {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (A B : Ω → ℝ) (hA : A ∈ Linf P) (hB : B ∈ Linf P) : ∃ (LA LB LC : Ω → ℝ), LA ∈ Linf P ∧ LB ∈ Linf P ∧ LC ∈ Linf P ∧ IsPTailOf P p LA A ∧ IsPTailOf P p LB B ∧ IsPTailOf P p LC (fun ω => A ω + B ω) ∧ LC = fun ω => LA ω + LB ω := by sorry

end TailRiskTheory.Generator
