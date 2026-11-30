-- Prove2me | Theorems.hex_7d.hex_fa.Thm_GlobalTheory_KnownTwist_val_map
-- name    : GlobalTheory.KnownTwist.val_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:21:58.184602+00:00
-- url     : https://prove2.me/theorems/7dfa2156-908b-5cc1-9536-c6869980c201
-- title:
--   Known Twist: val map
-- statement:
--   The Known Twist construction uses the val map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ThetaFrameValueKnownOfTwoTorsionTranslate.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ThetaFrameValueKnownOfTwoTorsionTranslate.lean#L37-L41

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_a1.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyNormalFormDetRatioTwoTorsionTranslateStatement
import Definitions.hex_66.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueKnownOfPolarizedPullbackStatement
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_c1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNormalisedIsoPullbackMulByM
import Definitions.hex_4a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNormalisingUnitSimilitudeOrigin
import Definitions.hex_b8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueKnownOfTwoTorsionTranslate
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.KnownTwist
open GlobalTheory.KeyEq (trl IsTrl)
variable {X X' Y Y' Z : Scheme.{0}} {L : LB X} {L' : LB X'} {K : Type} [Fintype K]

theorem GlobalTheory.KnownTwist.val_map {φ : K → (Y' ⟶ X)} {ε : K → ℤ} (t : LB.Gen (LB.LinComb L φ ε)) (r : Z ⟶ Y) (h : Y ⟶ Y') (z : Z)
    {J : (Z ⟶ X) → L.ι} (hJ : Good L z J) :
    val t (r ≫ h) z J = Units.map (r.stalkMap z).hom.toMonoidHom (val t h (r z) (fun ψ => J (r ≫ ψ))) := by sorry
