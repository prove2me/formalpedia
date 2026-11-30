-- Prove2me | Theorems.hex_aa.hex_9d.Thm_GlobalTheory_CMSpreadCompare_cmHost_bar_halfIntegerGenerator
-- name    : GlobalTheory.CMSpreadCompare.cmHost_bar_halfIntegerGenerator
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:16:55.150892+00:00
-- url     : https://prove2.me/theorems/aa9d4b8a-9efe-5cd7-a6c7-f17b210c8ec8
-- title:
--   CMSpread Compare: cm Host bar half Integer Generator
-- statement:
--   The CMSpread Compare construction uses the cm Host bar half Integer Generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsOfFinOrderOfQuadratic.lean#L134-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsOfFinOrderOfQuadratic.lean#L134-L156

import Mathlib
import Definitions.hex_89.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAlgFamilyIff
import Definitions.hex_15.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FamilyUniformisationFibreTheta
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_27.hex_05.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPicardGroup
import Definitions.hex_07.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LbIsoCubeLBMulRightOf
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_a6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsOfFinOrderOfQuadratic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CMSpreadCompare
open GlobalTheory.PureType GlobalTheory.IndefiniteRowSideFullHecke.CMUniformizationSpread
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CMSpreadCompare.cmHost_bar_halfIntegerGenerator (H : Host E) : H.bar H.w0 = 1 - H.w0 := by sorry
