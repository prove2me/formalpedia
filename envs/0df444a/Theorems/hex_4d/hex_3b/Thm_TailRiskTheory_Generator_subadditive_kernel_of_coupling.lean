-- Prove2me | Theorems.hex_4d.hex_3b.Thm_TailRiskTheory_Generator_subadditive_kernel_of_coupling
-- name    : TailRiskTheory.Generator.subadditive_kernel_of_coupling
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-13T08:14:22.217572+00:00
-- url     : https://prove2.me/theorems/4d3b91b4-9d1c-5eee-b7c2-94de7f438bbc
-- title:
--   Subadditive lift kernel, conditional on a pointwise-coupled realization
-- statement:
--   Let $\rho$ be subadditive on $L^\infty$, $0<p<1$, $A,B\in L^\infty$, and suppose $p$-tail representatives $LA,LB$ of $A,B$ exist together with a representative $LC$ of $A+B$ which is pointwise the sum $LC=LA+LB$. Then the subadditive lift inequality holds for these representatives: $\rho(LC)\le\rho(LA)+\rho(LB)$, by applying subadditivity of $\rho$ to $LA,LB$ and rewriting $LC$ as the pointwise sum. This isolates the coupling-existence content of the subadditive lift kernel of Theorem 1(ii) of Liu--Wang, *A Theory for Measures of Tail Risk*, as the explicit hypothesis `hcoupl`; the pointwise (rather than a.s.) summation is without loss, since modifying $LC$ on a null set to the exact sum does not change its law, hence preserves `IsPTailOf`.
--
--   **Formalization Note** `IsSubadditive P rho` is subadditivity on $L^\infty$ = `Linf P`; `IsPTailOf P p LA A` means $\mathrm{distFn}(A)=\mathrm{tailDistFn}(LA)$.
-- source:
--   Liu--Wang, A Theory for Measures of Tail Risk, Theorem 1(ii) subadditive kernel (reduction form)

import Mathlib
import Definitions.hex_4d.hex_f3.Def_TailRiskTheory_Generator_Model
open MeasureTheory ProbabilityTheory
namespace TailRiskTheory.Generator
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)
open StochasticOrders.Convex (ConvexOrder)

theorem subadditive_kernel_of_coupling {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (rho : (Ω → ℝ) → ℝ) (hsub : IsSubadditive P rho)
    (A B : Ω → ℝ) (hA : A ∈ Linf P) (hB : B ∈ Linf P)
    (hcoupl : ∃ (LA LB LC : Ω → ℝ), LA ∈ Linf P ∧ LB ∈ Linf P ∧ LC ∈ Linf P ∧
      IsPTailOf P p LA A ∧ IsPTailOf P p LB B ∧ IsPTailOf P p LC (fun ω => A ω + B ω) ∧
      LC = (fun ω => LA ω + LB ω)) :
    ∃ (LA LB LC : Ω → ℝ), LA ∈ Linf P ∧ LB ∈ Linf P ∧ LC ∈ Linf P ∧
      IsPTailOf P p LA A ∧ IsPTailOf P p LB B ∧ IsPTailOf P p LC (fun ω => A ω + B ω) ∧
      rho LC ≤ rho LA + rho LB := by sorry

end TailRiskTheory.Generator
