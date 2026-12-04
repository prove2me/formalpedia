-- Prove2me | Theorems.hex_c1.hex_c6.Thm_PositivityTheory_HtPt_Ce_coeff_cocycle
-- name    : PositivityTheory.HtPt.Ce.coeff_cocycle
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:43:27.429589+00:00
-- url     : https://prove2.me/theorems/c1c67bac-8bb3-51d4-bd74-08fcedcc3d08
-- title:
--   Ce: coeff cocycle
-- statement:
--   The Ce construction uses the coeff cocycle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/IsPullbackWhisker.lean#L942-L955
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/IsPullbackWhisker.lean#L942-L955

import Definitions.hex_4d.hex_29.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1PointPowerExpand
import Definitions.hex_05.hex_8a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieBc
import Definitions.hex_5b.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModelStatement
import Definitions.hex_cc.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartJetTrD
import Definitions.hex_0f.hex_30.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBMapPf
import Definitions.hex_7e.hex_fe.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdLB
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_89.hex_97.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdLocal
import Definitions.hex_10.hex_74.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdUniv
import Definitions.hex_28.hex_38.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbFrob
import Definitions.hex_fa.hex_fc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLieLieModel
import Mathlib
import Definitions.hex_8c.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GtPtsVal
import Definitions.hex_e6.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_FnOfComp
import Definitions.hex_6d.hex_da.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueCharacterOfMul
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_93.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_GeneratorPullback_PullAlong
import Definitions.hex_7f.hex_2e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsPullbackWhisker
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ce
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorusUnit
open AddMonoidAlgebra (single)
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X] {Y : Over S}
variable (a : (splitTorus S X ⊗ Y).left ⟶ Y.left) (δ : Γ(Y.left, ⊤)) (hδ : δ * δ = 0)
    (ha : ∀ (R : CommRingCat.{0}) (φ : torusRing ZU X ⟶ R) (y : Spec R ⟶ Y.left),
      (evA (prodPoint φ y ≫ a)).hom δ = (evA y).hom δ)
    (ρ : Γ((splitTorus S X ⊗ Y).left, ⊤))
    (h0 : ∀ (R : CommRingCat.{0}) (φ : torusRing ZU X ⟶ R) (y : Spec R ⟶ Y.left), (evA y).hom δ = 0 →
      (value φ y).hom ρ = 1)
    (hc : ∀ (R : CommRingCat.{0}) (φ φ' ψ : torusRing ZU X ⟶ R) (y : Spec R ⟶ Y.left),
      (∀ x : X, ψ.hom (single x 1) = φ.hom (single x 1) * φ'.hom (single x 1)) →
      (value ψ y).hom ρ = (value φ (prodPoint φ' y ≫ a)).hom ρ * (value φ' y).hom ρ)
include hδ ha h0 hc

theorem PositivityTheory.HtPt.Ce.coeff_cocycle (R : CommRingCat.{0}) (φ : torusRing ZU X ⟶ R) (y : Spec R ⟶ Y.left) :
    ((expand (X := X) y).hom ρ - 1).coeff 0 =
      ((expand (X := X) (prodPoint φ y ≫ a)).hom ρ - 1).coeff 0 + ((value φ y).hom ρ - 1) := by sorry
