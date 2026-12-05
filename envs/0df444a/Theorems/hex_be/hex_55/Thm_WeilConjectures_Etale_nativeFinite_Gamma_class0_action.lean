-- Prove2me | Theorems.hex_be.hex_55.Thm_WeilConjectures_Etale_nativeFinite_Gamma_class0_action
-- name    : WeilConjectures.Etale.nativeFinite_Gamma_class0_action
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T08:06:33.962446+00:00
-- url     : https://prove2.me/theorems/be556e85-9df6-5834-a069-62e961ca1f3f
-- title:
--   Action of $\Gamma_0$ on degree-zero classes
-- statement:
--   For finite $p$ and a map $c:\mathbb Z_P\to F$, $\Gamma_0$ sends the degree-zero class of $c$ to that of $\beta\circ p_*(c)$, with $\beta:\mathbb Z_Q\to p_*\mathbb Z_P$ the canonical map.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.4, p. 215. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Mathlib
import Definitions.hex_cf.hex_75.Def_WeilConjectures_Etale_NativeFiniteGammaCocycleActionDegDefs
import Definitions.hex_36.hex_38.Def_WeilConjectures_Etale_O4e8e0

attribute [local instance] WeilConjectures.Etale.preservesInjectivePushforwardNativeFiniteGammaCocycle

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory HomologicalComplex Opposite
open WeilConjectures.Etale

open WeilConjectures.TraceFormula.Additivity (gammaPlus)
open WeilConjectures.CurveTrace (exactMappedInjectiveResolution exactMappedInjectiveResolutionCochainIso)
open WeilConjectures.HigherDirectImage.Curve (bcTopIsTerminal)
open WeilConjectures.PoincareDuality.TraceFK
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.nativeFinite_Gamma_class0_action
    {P Q S : Scheme.{0}} (p : P ⟶ Q) [IsFinite p] (q : Q ⟶ S)
    {F : SmallEtaleAbelianSheaf P} (R : InjectiveResolution F)
    (c : const P (AddCommGrpCat.of (ULift.{1} ℤ)) ⟶ R.cocomplex.X 0)
    (hc : c ≫ R.cocomplex.d 0 1 = 0) :
    let Pp := smallEtalePushforward p
    let G := smallEtalePushforward q
    let H := smallEtalePushforward (p ≫ q)
    let LR := resolutionPlus R
    let J := exactMappedInjectiveResolution Pp R
    let d : resolutionPlus J ≅ Pp.mapCochainComplexPlus.obj LR :=
      ObjectProperty.isoMk _ (exactMappedInjectiveResolutionCochainIso Pp R)
    let γ := gammaPlus Pp (smallEtalePushforwardComp p q).inv LR
    let w := γ ≫ G.mapCochainComplexPlus.map d.inv
    let tH := (pushHomologyExtendNatIsoReadback H 0).app R.cocomplex
    let tG := (pushHomologyExtendNatIsoReadback G 0).app J.cocomplex
    let Γ := tH.inv ≫ homologyMap w.hom ((0 : ℕ) : ℤ) ≫ tG.hom
    let eP := freeSheafTerminalIso (smallEtaleSiteTopology P) (termIsTerminal P)
    let eQ := freeSheafTerminalIso (smallEtaleSiteTopology Q) (termIsTerminal Q)
    let aP := (freeSheafFunctor (smallEtaleSiteTopology P)).mapIso
      ((bcTopIsTerminal (p ≫ q)).uniqueUpToIso (termIsTerminal P))
    let aQ := (freeSheafFunctor (smallEtaleSiteTopology Q)).mapIso
      ((bcTopIsTerminal q).uniqueUpToIso (termIsTerminal Q))
    let cS := aP.hom ≫ eP.hom ≫ c
    let hcS : cS ≫ R.cocomplex.d 0 1 = 0 := by
      simp only [cS, Category.assoc, hc, comp_zero]
    let cQ := aQ.hom ≫ eQ.hom ≫ betaConst p (AddCommGrpCat.of (ULift.{1} ℤ)) ≫ Pp.map c
    let hcQ : cQ ≫ J.cocomplex.d 0 1 = 0 := by
      change (aQ.hom ≫ eQ.hom ≫ betaConst p (AddCommGrpCat.of (ULift.{1} ℤ)) ≫ Pp.map c) ≫
        Pp.map (R.cocomplex.d 0 1) = 0
      simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, hc,
        Functor.map_zero, comp_zero]
    Γ.hom.app (op (topEtale S))
      (o4e8class0 (smallEtaleSiteTopology S) (smallEtaleBaseChange (p ≫ q)) R cS hcS) =
    o4e8class0 (smallEtaleSiteTopology S) (smallEtaleBaseChange q) J cQ hcQ := by sorry
