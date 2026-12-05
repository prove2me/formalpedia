-- Prove2me | Theorems.hex_59.hex_69.Thm_WeilConjectures_Etale_nativeFinite_Gamma_cocycle_action_deg
-- name    : WeilConjectures.Etale.nativeFinite_Gamma_cocycle_action_deg
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T08:06:43.253836+00:00
-- url     : https://prove2.me/theorems/596938a1-69f9-54cf-a9b3-3ccf3e482489
-- title:
--   Action of the comparison $\Gamma$ on a cocycle in degree $n+1$
-- statement:
--   For $R$ an injective resolution of $F$ on $P$, $p$ finite and a cocycle $c$ of degree $n+1$, the comparison $\Gamma$ between the cohomology of $(qp)_*R$ and of $q_*$ of a resolution of $p_*F$ sends the class of $c$ to the class of its image.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.4, p. 215; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.20.2 (tag 05TI), p. 71 (right derived functors computed on injective resolutions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Mathlib
import Definitions.hex_cf.hex_75.Def_WeilConjectures_Etale_NativeFiniteGammaCocycleActionDegDefs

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

theorem WeilConjectures.Etale.nativeFinite_Gamma_cocycle_action_deg
    {P Q S : Scheme.{0}} (p : P ⟶ Q) [IsFinite p] (q : Q ⟶ S)
    {F : SmallEtaleAbelianSheaf P} (R : InjectiveResolution F) (n : ℕ)
    (c : const P (AddCommGrpCat.of (ULift.{1} ℤ)) ⟶ R.cocomplex.X (n + 1))
    (hc : c ≫ R.cocomplex.d (n + 1) (n + 2) = 0) :
    let Pp := smallEtalePushforward p
    let G := smallEtalePushforward q
    let H := smallEtalePushforward (p ≫ q)
    let LR := resolutionPlus R
    let J := exactMappedInjectiveResolution Pp R
    let d : resolutionPlus J ≅ Pp.mapCochainComplexPlus.obj LR :=
      ObjectProperty.isoMk _ (exactMappedInjectiveResolutionCochainIso Pp R)
    let γ := gammaPlus Pp (smallEtalePushforwardComp p q).inv LR
    let w := γ ≫ G.mapCochainComplexPlus.map d.inv
    let tH := (pushHomologyExtendNatIsoReadback H (n + 1)).app R.cocomplex
    let tG := (pushHomologyExtendNatIsoReadback G (n + 1)).app J.cocomplex
    let Γ := tH.inv ≫ homologyMap w.hom ((n + 1 : ℕ) : ℤ) ≫ tG.hom
    let eP := freeSheafTerminalIso (smallEtaleSiteTopology P) (termIsTerminal P)
    let eQ := freeSheafTerminalIso (smallEtaleSiteTopology Q) (termIsTerminal Q)
    let aP := (freeSheafFunctor (smallEtaleSiteTopology P)).mapIso
      ((bcTopIsTerminal (p ≫ q)).uniqueUpToIso (termIsTerminal P))
    let aQ := (freeSheafFunctor (smallEtaleSiteTopology Q)).mapIso
      ((bcTopIsTerminal q).uniqueUpToIso (termIsTerminal Q))
    let cS := aP.hom ≫ eP.hom ≫ c
    let hcS : cS ≫ R.cocomplex.d (n + 1) (n + 2) = 0 := by
      simp only [cS, Category.assoc, hc, comp_zero]
    let cQ := aQ.hom ≫ eQ.hom ≫ betaConst p (AddCommGrpCat.of (ULift.{1} ℤ)) ≫ Pp.map c
    let hcQ : cQ ≫ J.cocomplex.d (n + 1) (n + 2) = 0 := by
      change (aQ.hom ≫ eQ.hom ≫ betaConst p (AddCommGrpCat.of (ULift.{1} ℤ)) ≫ Pp.map c) ≫
        Pp.map (R.cocomplex.d (n + 1) (n + 2)) = 0
      simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, hc,
        Functor.map_zero, comp_zero]
    Γ.hom.app (op (topEtale S))
      (cocycleClass (smallEtaleSiteTopology S) (smallEtaleBaseChange (p ≫ q)) R n cS hcS) =
    cocycleClass (smallEtaleSiteTopology S) (smallEtaleBaseChange q) J n cQ hcQ := by sorry
