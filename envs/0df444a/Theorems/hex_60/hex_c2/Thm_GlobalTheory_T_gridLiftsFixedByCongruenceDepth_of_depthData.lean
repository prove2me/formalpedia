-- Prove2me | Theorems.hex_60.hex_c2.Thm_GlobalTheory_T_gridLiftsFixedByCongruenceDepth_of_depthData
-- name    : GlobalTheory.T.gridLiftsFixedByCongruenceDepth_of_depthData
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T22:17:39.415825+00:00
-- url     : https://prove2.me/theorems/60c27439-35c7-54c1-8962-2d1f89de7705
-- title:
--   T: grid Lifts Fixed By Congruence Depth of depth Data
-- statement:
--   The T construction uses the grid Lifts Fixed By Congruence Depth of depth Data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridLiftsFixedByCongruenceDepthOfDepthDataStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridLiftsFixedByCongruenceDepthOfDepthDataStatement.lean#L11-L12

import Mathlib
import Definitions.hex_a4.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridLiftsFixedByCongruenceDepthOfDepthData
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_91.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridLiftsFixedByCongruenceDepthOfDepthDataStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gridLiftsFixedByCongruenceDepth_of_depthData : DepFixed → DatumDep → PartFixed := by sorry
