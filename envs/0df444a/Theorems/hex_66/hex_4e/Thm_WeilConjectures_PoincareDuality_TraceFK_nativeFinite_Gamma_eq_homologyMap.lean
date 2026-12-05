-- Prove2me | Theorems.hex_66.hex_4e.Thm_WeilConjectures_PoincareDuality_TraceFK_nativeFinite_Gamma_eq_homologyMap
-- name    : WeilConjectures.PoincareDuality.TraceFK.nativeFinite_Gamma_eq_homologyMap
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:57:48.412482+00:00
-- url     : https://prove2.me/theorems/664e6451-34ae-523d-823d-e878991222c5
-- title:
--   Composition with a finite pushforward as a homology map
-- statement:
--   For $p:P\to Q$ finite and $q:Q\to S$, with an injective resolution $R$ of $F$ on $P$: the comparison of $R^2(q\circ p)_*$ with $R^2q_*\circ p_*$ is the homology map of the pushed-forward resolutions.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Mathlib
import Definitions.hex_9d.hex_1d.Def_WeilConjectures_PoincareDuality_TraceFKNativeFiniteGammaHomology

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory HomologicalComplex Opposite
open WeilConjectures.Etale

open WeilConjectures.TraceFormula.Additivity (gammaPlus)
open WeilConjectures.CurveTrace (exactMappedInjectiveResolution exactMappedInjectiveResolutionCochainIso)
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.PoincareDuality.TraceFK.preservesInjectivePushforwardNativeFiniteGammaHomology

theorem WeilConjectures.PoincareDuality.TraceFK.nativeFinite_Gamma_eq_homologyMap
    {P Q S : Scheme.{0}} (p : P ⟶ Q) [IsFinite p] (q : Q ⟶ S)
    {F : SmallEtaleAbelianSheaf P} (R : InjectiveResolution F) :
    let Pp := smallEtalePushforward p
    let G := smallEtalePushforward q
    let H := smallEtalePushforward (p ≫ q)
    let LR := resolutionPlus R
    let J := exactMappedInjectiveResolution Pp R
    let d : resolutionPlus J ≅ Pp.mapCochainComplexPlus.obj LR :=
      ObjectProperty.isoMk _ (exactMappedInjectiveResolutionCochainIso Pp R)
    let γ := gammaPlus Pp (smallEtalePushforwardComp p q).inv LR
    let w := γ ≫ G.mapCochainComplexPlus.map d.inv
    let tH := (pushHomologyExtendNatIsoReadback H 2).app R.cocomplex
    let tG := (pushHomologyExtendNatIsoReadback G 2).app J.cocomplex
    let Γ := tH.inv ≫ homologyMap w.hom 2 ≫ tG.hom
    let m : (H.mapHomologicalComplex (.up ℕ)).obj R.cocomplex ⟶
        (G.mapHomologicalComplex (.up ℕ)).obj J.cocomplex :=
      (NatTrans.mapHomologicalComplex (smallEtalePushforwardComp p q).inv (.up ℕ)).app R.cocomplex
    Γ = homologyMap m 2 := by sorry
