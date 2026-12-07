-- Prove2me | Theorems.hex_7c.hex_8a.Thm_GlobalTheory_Asc_partFixed_of_depFixed
-- name    : GlobalTheory.Asc.partFixed_of_depFixed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:53:58.764758+00:00
-- url     : https://prove2.me/theorems/7c8acb50-c159-55cc-b380-506fae6f849a
-- title:
--   Asc: part Fixed of dep Fixed
-- statement:
--   The Asc construction uses the part Fixed of dep Fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridLiftsFixedByCongruenceDepthOfDepthData.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridLiftsFixedByCongruenceDepthOfDepthData.lean#L13-L27

import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_a4.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridLiftsFixedByCongruenceDepthOfDepthData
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
noncomputable section
open GlobalTheory GlobalTheory.Asc

theorem GlobalTheory.Asc.partFixed_of_depFixed : DepFixed → DatumDep → PartFixed := by sorry
