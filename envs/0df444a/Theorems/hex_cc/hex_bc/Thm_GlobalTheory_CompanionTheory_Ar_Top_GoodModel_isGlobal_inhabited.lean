-- Prove2me | Theorems.hex_cc.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_Top_GoodModel_isGlobal_inhabited
-- name    : GlobalTheory.CompanionTheory.Ar.Top.GoodModel.isGlobal_inhabited
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:15:11.962885+00:00
-- url     : https://prove2.me/theorems/ccbc301b-55a9-51ec-97d8-34af89056ec2
-- title:
--   Good Model: is Global inhabited
-- statement:
--   The Good Model construction uses the is Global inhabited property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/DivisibilityTowers/NotIsGlobalPrimePow.lean#L28-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/DivisibilityTowers/NotIsGlobalPrimePow.lean#L28-L37

import Mathlib
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_b1.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverOfIsIso
import Definitions.hex_bc.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabMapOfBaseEq
import Definitions.hex_9b.hex_69.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_ExistsGoodLevel
import Definitions.hex_80.hex_8d.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_ModuliNonemptyOfObj
import Definitions.hex_e4.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ToMatrixTrFormBaseChange
import Definitions.hex_00.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_OneAddZeta21PowSevenAddPowFourteenEqZero
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_3b.hex_12.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_NotIsGlobalPrimePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.GoodModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Models GlobalTheory.Models.RankZero
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}

theorem GlobalTheory.CompanionTheory.Ar.Top.GoodModel.isGlobal_inhabited (hG : Given) :
    ∃ (H : Host HostModel.E21) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (l : Level H) (c : Coeff l)
      (Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)), 1 ≤ D.p ∧ 1 ≤ D.q ∧ IsGlobal Xo l c Y := by sorry
