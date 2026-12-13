-- Prove2me | Theorems.hex_b2.hex_13.Thm_TailRiskTheory_Generator_theorem_1_ii_of_indep_bernoulli
-- name    : TailRiskTheory.Generator.theorem_1_ii_of_indep_bernoulli
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-13T05:28:05.732796+00:00
-- url     : https://prove2.me/theorems/b21344a0-a253-5d2e-8362-f1f63f7587ac
-- title:
--   Theorem 1(ii) under an independent-Bernoulli richness hypothesis (gated)
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a probability space, $p\in(0,1)$, and $(\rho,\rho^*)$ a $p$-tail pair. Suppose the space is rich enough that for every pair $X,Y\in L^\infty(P)$ there is a $\mathrm{Bern}(p)$ variable independent of $(X,Y)$. Then Theorem 1(ii) holds in full: if $\rho$ is subadditive (resp. convex, resp. $\prec_{cx}$-monotone) then so is $\rho^*$:
--
--   $$
--   (\rho\text{ subadditive}\Rightarrow\rho^*\text{ subadditive})\ \wedge\ (\rho\text{ convex}\Rightarrow\rho^*\text{ convex})\ \wedge\ (\rho\prec_{cx}\text{-monotone}\Rightarrow\rho^*\prec_{cx}\text{-monotone}).
--   $$
--
--   For each property, the bottom-mass mixtures $X\mapsto e_XB_{01}+X(1-B_{01})$ built from one Bernoulli variable independent of the pair are $p$-tail representatives (Eq. (14) of Liu--Wang, *A Theory for Measures of Tail Risk*: placing mass $p$ at or below the essential infimum does not change the $p$-tail law), and they respect sums, convex combinations and (with a common bottom level) the convex order. The transfer $\rho^*(X)=\rho(\widetilde X)$ for representatives then transports each property from $\rho$ to $\rho^*$. This is the gated form of Theorem 1(ii): the richness hypothesis is the paper's implicit assumption and does not follow from atomlessness alone.
--
--   **Formalization Note** `IsPTailOf P p X L` means $\mathrm{distFn}(L)=\mathrm{tailDistFn}(X)$ (base first, representative second); `IsPTailPair P p rho rhoStar` is law-invariance of $\rho^*$ plus $\rho(X)=\rho^*(Z)$ for every representative pair; `IsBernoulli P p B` is measurability, $\{0,1\}$-valuedness and $P(B=1)=p$; `Linf P` is $L^\infty(P)$.
-- source:
--   Liu--Wang, A Theory for Measures of Tail Risk, Theorem 1(ii) p.9, Eq.(14) p.7 (gated consolidated form)

import Mathlib
import Definitions.hex_4d.hex_f3.Def_TailRiskTheory_Generator_Model
open MeasureTheory ProbabilityTheory
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

namespace TailRiskTheory.Generator

theorem theorem_1_ii_of_indep_bernoulli {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (rho rhoStar : (Ω → ℝ) → ℝ) (hpair : IsPTailPair P p rho rhoStar)
    (hrich : ∀ X ∈ Linf P, ∀ Y ∈ Linf P, ∃ B01 : Ω → ℝ,
      IsBernoulli P p B01 ∧ IndepFun B01 (fun ω => (X ω, Y ω)) P) :
    (IsSubadditive P rho → IsSubadditive P rhoStar) ∧
    (IsConvexRM P rho → IsConvexRM P rhoStar) ∧
    (IsCxMonotone P rho → IsCxMonotone P rhoStar) := by sorry

end TailRiskTheory.Generator
