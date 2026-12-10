-- Prove2me | Theorems.hex_c7.hex_8f.Thm_FiniteEnergyPlane_tangentMap_injective_immersion_totallyReal
-- name    : FiniteEnergyPlane.tangentMap_injective_immersion_totallyReal
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-10T09:28:57.778565+00:00
-- url     : https://prove2.me/theorems/c78fcb75-416c-5460-90ea-2877213b504d
-- title:
--   The tangent map of a totally real injective immersion is a totally real injective immersion
-- statement:
--   Let $E,F$ be finite-dimensional real normed spaces and $f:F\to E$ smooth, injective and with injective derivative on an open set $U\subseteq F$. Let $Tf:F\times F\to E\times E$, $Tf(y,\eta)=(f(y),Df(y)\eta)$. Then:
--
--   * $Tf$ is smooth and injective on $U\times F$, and $D(Tf)(y,\eta)$ is injective for every $(y,\eta)\in U\times F$;
--   * let $J:E\to\mathcal{L}(E,E)$ and $(y,\eta)\in U\times F$ be such that $J(f(y))$ is injective and $E=Df(y)F\oplus J(f(y))Df(y)F$. Put $J^T(a,b)=\big(J(f(y))a,\;J(f(y))b+DJ(f(y))[Df(y)\eta]\,a\big)$ and $W=D(Tf)(y,\eta)(F\times F)$. Then $E\times E=W\oplus J^T W$.
--
--   Role: the tangent bundle of a totally real submanifold is totally real for the tangent almost complex structure.
--
--   **Formalization Note** Direct sums are `IsCompl` of submodules; $DJ$ is `fderiv ℝ J`. The second part is pointwise and does not assume $J^2=-1$.
-- source:
--   Standard

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Let `f : F → E` be smooth, injective and immersive on an open set `U ⊆ F`. Its tangent map
`Tf (y, η) = (f y, Df(y) η)` is smooth, injective and immersive on `U × F`. If moreover `J(f y)` is injective
and `Df(y)(F)`, `J(f y) Df(y)(F)` are complementary in `E`, then the range of `D(Tf)(y, η)` and its image under
`J^T (a, b) = (J(f y) a, J(f y) b + DJ(f y)[Df(y) η] a)` are complementary in `E × E`. -/
theorem tangentMap_injective_immersion_totallyReal {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y)) :
    ContDiffOn ℝ ∞ (fun p : F × F => (f p.1, fderiv ℝ f p.1 p.2)) (U ×ˢ Set.univ) ∧
    Set.InjOn (fun p : F × F => (f p.1, fderiv ℝ f p.1 p.2)) (U ×ˢ Set.univ) ∧
    (∀ p ∈ U ×ˢ (Set.univ : Set F), Function.Injective
      (fderiv ℝ (fun p : F × F => (f p.1, fderiv ℝ f p.1 p.2)) p)) ∧
    ∀ J : E → E →L[ℝ] E, ∀ p ∈ U ×ˢ (Set.univ : Set F), Function.Injective (J (f p.1)) →
      IsCompl (LinearMap.range (fderiv ℝ f p.1 : F →ₗ[ℝ] E))
        ((LinearMap.range (fderiv ℝ f p.1 : F →ₗ[ℝ] E)).map (J (f p.1) : E →ₗ[ℝ] E)) →
      IsCompl (LinearMap.range (fderiv ℝ (fun p : F × F => (f p.1, fderiv ℝ f p.1 p.2)) p :
          F × F →ₗ[ℝ] E × E))
        ((LinearMap.range (fderiv ℝ (fun p : F × F => (f p.1, fderiv ℝ f p.1 p.2)) p :
          F × F →ₗ[ℝ] E × E)).map
          ((((J (f p.1)).comp (ContinuousLinearMap.fst ℝ E E)).prod
            ((J (f p.1)).comp (ContinuousLinearMap.snd ℝ E E) +
              (fderiv ℝ J (f p.1) (fderiv ℝ f p.1 p.2)).comp (ContinuousLinearMap.fst ℝ E E)) :
            E × E →L[ℝ] E × E) : E × E →ₗ[ℝ] E × E)) := by
  sorry

end FiniteEnergyPlane
