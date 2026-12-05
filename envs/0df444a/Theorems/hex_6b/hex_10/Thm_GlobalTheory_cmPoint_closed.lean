-- Prove2me | Theorems.hex_6b.hex_10.Thm_GlobalTheory_cmPoint_closed
-- name    : GlobalTheory.cmPoint_closed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T18:09:29.512048+00:00
-- url     : https://prove2.me/theorems/6b103b95-b5f4-525a-a2b5-9312c7012314
-- title:
--   Global Theory: cm Point closed
-- statement:
--   The Global Theory construction uses the cm Point closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/CmPointClosed.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/CmPointClosed.lean#L22-L23

import Mathlib
import Definitions.hex_32.hex_e8.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_FiniteDimensionalBase
import Definitions.hex_c3.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsFgForallOverLbIso
import Definitions.hex_62.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVarietyStatement
import Definitions.hex_c0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditionalStatement
import Definitions.hex_06.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CmPointClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PureType
open scoped CategoryTheory.Obj
open GlobalTheory
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj

theorem GlobalTheory.cmPoint_closed : _root_.GlobalTheory.CMPoint := by sorry
