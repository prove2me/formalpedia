-- Prove2me | Theorems.hex_d7.hex_c0.Thm_TailRiskTheory_Generator_convex_kernel_of_coupling
-- name    : TailRiskTheory.Generator.convex_kernel_of_coupling
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-13T08:14:33.48732+00:00
-- url     : https://prove2.me/theorems/d7c06c6d-6b8b-56c3-a4ca-75b1c3c70822
-- title:
--   Convex lift kernel, conditional on a pointwise-coupled realization
-- statement:
--   Let $\rho$ be convex on $L^\infty$, $0<p<1$, $X,Y\in L^\infty$, $\lambda\in[0,1]$, and suppose $p$-tail representatives $LX,LY$ of $X,Y$ exist together with a representative $LC$ of $\lambda X+(1-\lambda)Y$ which is pointwise the convex combination $LC=\lambda LX+(1-\lambda)LY$. Then the convex lift inequality holds for these representatives: $\rho(LC)\le\lambda\rho(LX)+(1-\lambda)\rho(LY)$, by applying convexity of $\rho$ to $LX,LY$ and rewriting $LC$ as the combination. This isolates the coupling-existence content of the convex lift kernel of Theorem 1(ii) of Liu--Wang, *A Theory for Measures of Tail Risk*, as the explicit hypothesis `hcoupl`; pointwise equality is without loss since a.e. equality preserves laws, hence `IsPTailOf`.
--
--   **Formalization Note** `IsConvexRM P rho` is convexity on $L^\infty$ = `Linf P`; `IsPTailOf P p LX X` means $\mathrm{distFn}(X)=\mathrm{tailDistFn}(LX)$.
-- source:
--   Liu--Wang, A Theory for Measures of Tail Risk, Theorem 1(ii) convex kernel (reduction form)

import Mathlib
import Definitions.hex_4d.hex_f3.Def_TailRiskTheory_Generator_Model
open MeasureTheory ProbabilityTheory
namespace TailRiskTheory.Generator
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)
open StochasticOrders.Convex (ConvexOrder)

theorem convex_kernel_of_coupling {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (rho : (Ω → ℝ) → ℝ) (hconv : IsConvexRM P rho)
    (X Y : Ω → ℝ) (hX : X ∈ Linf P) (hY : Y ∈ Linf P) (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hcoupl : ∃ (LX LY LC : Ω → ℝ), LX ∈ Linf P ∧ LY ∈ Linf P ∧ LC ∈ Linf P ∧
      IsPTailOf P p LX X ∧ IsPTailOf P p LY Y ∧
      IsPTailOf P p LC (fun ω => lam * X ω + (1 - lam) * Y ω) ∧
      LC = (fun ω => lam * LX ω + (1 - lam) * LY ω)) :
    ∃ (LX LY LC : Ω → ℝ), LX ∈ Linf P ∧ LY ∈ Linf P ∧ LC ∈ Linf P ∧
      IsPTailOf P p LX X ∧ IsPTailOf P p LY Y ∧
      IsPTailOf P p LC (fun ω => lam * X ω + (1 - lam) * Y ω) ∧
      rho LC ≤ lam * rho LX + (1 - lam) * rho LY := by sorry

end TailRiskTheory.Generator
