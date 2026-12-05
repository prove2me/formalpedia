-- Prove2me | Theorems.hex_9f.hex_e5.Thm_WeilConjectures_PoincareDuality_TraceFK_nativeFinite_compositor_resolution_fac
-- name    : WeilConjectures.PoincareDuality.TraceFK.nativeFinite_compositor_resolution_fac
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:39:05.507473+00:00
-- url     : https://prove2.me/theorems/9fe561dc-b387-5d34-b9b7-208d8836a466
-- title:
--   Composition with a finite pushforward on resolutions
-- statement:
--   For $p:P\to Q$ finite and $q:Q\to S$, with an injective resolution $R$ of $F$ on $P$: the identification $R(q\circ p)_*\cong Rq_*\circ p_*$ is computed on $R$ by the composite of pushforwards.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Mathlib
import Definitions.hex_13.hex_1c.Def_WeilConjectures_PoincareDuality_TraceFKNativeFiniteCompositorResolution

open WeilConjectures WeilConjectures.PoincareDuality WeilConjectures.TraceFormula
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.TraceFormula.Additivity
open WeilConjectures.CurveTrace (exactMappedInjectiveResolution exactMappedInjectiveResolutionCochainIso)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
set_option maxHeartbeats 400000
attribute [local instance] WeilConjectures.PoincareDuality.TraceFK.preservesInjectivePushforwardNativeFiniteCompositorResolution

theorem WeilConjectures.PoincareDuality.TraceFK.nativeFinite_compositor_resolution_fac
    {P Q S : Scheme.{0}} (p : P ⟶ Q) [IsFinite p] (q : Q ⟶ S)
    {F : SmallEtaleAbelianSheaf P} (R : InjectiveResolution F) :
    let SP := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf P) 0
    let Pp := smallEtalePushforward p
    let G := smallEtalePushforward q
    let H := smallEtalePushforward (p ≫ q)
    let e := smallEtalePushforwardComp p q
    let LR := resolutionPlus R
    let J := exactMappedInjectiveResolution Pp R
    let d : resolutionPlus J ≅ Pp.mapCochainComplexPlus.obj LR :=
      ObjectProperty.isoMk _ (exactMappedInjectiveResolutionCochainIso Pp R)
    let u := (rightDerivedExactNatIso Pp).hom.app (SP.obj F) ≫
      (exactPlusSingleNatIso Pp 0).hom.app F
    let γ := gammaPlus Pp e.inv LR
    (derivedPushCompositionNatIso p q).hom.app (SP.obj F) ≫
      (derivedPush q).map u ≫
      (derivedPushResolutionIso G J).hom ≫
      DerivedCategory.Plus.Q.map (G.mapCochainComplexPlus.map d.hom) =
    (derivedPushResolutionIso H R).hom ≫ DerivedCategory.Plus.Q.map γ := by sorry
