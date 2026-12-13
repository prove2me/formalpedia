-- Prove2me | Theorems.hex_c2.hex_13.Thm_TailRiskTheory_Generator_convex_kernel_of_indep_bernoulli
-- name    : TailRiskTheory.Generator.convex_kernel_of_indep_bernoulli
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-13T04:51:15.162199+00:00
-- url     : https://prove2.me/theorems/c2139e3d-de07-582c-b795-325abd7582d9
-- title:
--   Convex tail-representative kernel under an independent Bernoulli variable (gated form)
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a probability space, $p\in(0,1)$, $X,Y\in L^\infty(P)$ and $\lambda\in[0,1]$. Suppose the space carries a Bernoulli variable $B_{01}\sim\mathrm{Bern}(p)$ independent of the pair $(X,Y)$. Then for every convex risk measure $\rho$ on $L^\infty(P)$ there exist $p$-tail representatives $L_X,L_Y,L_C\in L^\infty(P)$ of $X$, $Y$ and $\lambda X+(1-\lambda)Y$ respectively with $\rho(L_C)\le\lambda\rho(L_X)+(1-\lambda)\rho(L_Y)$:
--
--   $$
--   \exists\, L_X,L_Y,L_C:\quad \rho(L_C)\le\lambda\rho(L_X)+(1-\lambda)\rho(L_Y).
--   $$
--
--   The representatives are the bottom-mass mixtures $L_X = e_X B_{01} + X(1-B_{01})$ (and analogously for $Y$ and for the combination $\lambda X+(1-\lambda)Y$, with $e$ the essential infimum and coefficient $\lambda e_X+(1-\lambda)e_Y$). Placing mass $p$ at or below the essential infimum does not change the $p$-tail law (Eq. (14) of Liu--Wang, *A Theory for Measures of Tail Risk*), and because the SAME $B_{01}$ is used for all three, $L_C=\lambda L_X+(1-\lambda)L_Y$ pointwise, so convexity of $\rho$ closes the inequality. This is the gated form of the `convex_lift_kernel` conclusion of Theorem 1(ii): the independent-Bernoulli hypothesis is the paper's implicit richness assumption and is NOT implied by atomlessness alone.
--
--   **Formalization Note** `IsPTailOf P p X L` means $L\overset{d}{=}X^{(p)}$ (base first, representative second); `IsBernoulli P p B` is measurability, $\{0,1\}$-valuedness and $P(B=1)=p$; `IsConvexRM P rho` quantifies over $L^\infty(P)$ (`Linf`).
-- source:
--   Liu--Wang, A Theory for Measures of Tail Risk, Theorem 1(ii) p.9, Eq.(14) p.7 (gated convex kernel)

import Mathlib
import Definitions.hex_4d.hex_f3.Def_TailRiskTheory_Generator_Model
open MeasureTheory ProbabilityTheory
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

namespace TailRiskTheory.Generator

theorem convex_kernel_of_indep_bernoulli {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (rho : (Ω → ℝ) → ℝ) (hconv : IsConvexRM P rho)
    (X Y : Ω → ℝ) (hX : X ∈ Linf P) (hY : Y ∈ Linf P) (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hBern : ∃ B01 : Ω → ℝ, IsBernoulli P p B01 ∧ IndepFun B01 (fun ω => (X ω, Y ω)) P) :
    ∃ (LX LY LC : Ω → ℝ), LX ∈ Linf P ∧ LY ∈ Linf P ∧ LC ∈ Linf P ∧
      IsPTailOf P p LX X ∧ IsPTailOf P p LY Y ∧
      IsPTailOf P p LC (fun ω => lam * X ω + (1 - lam) * Y ω) ∧
      rho LC ≤ lam * rho LX + (1 - lam) * rho LY := by sorry

end TailRiskTheory.Generator
