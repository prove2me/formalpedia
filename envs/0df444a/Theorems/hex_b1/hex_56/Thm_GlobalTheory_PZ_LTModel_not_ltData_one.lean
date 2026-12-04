-- Prove2me | Theorems.hex_b1.hex_56.Thm_GlobalTheory_PZ_LTModel_not_ltData_one
-- name    : GlobalTheory.PZ.LTModel.not_ltData_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:22:18.945536+00:00
-- url     : https://prove2.me/theorems/b1564411-59a0-5357-afe6-f06b48004b98
-- title:
--   LTModel: not lt Data one
-- statement:
--   The LTModel construction uses the not lt Data one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LubinTateSeriesEqOfCoeffOneEq.lean#L262-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LubinTateSeriesEqOfCoeffOneEq.lean#L262-L288

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_ca.hex_be.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LubinTateSeriesEqOfCoeffOneEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Filter Topology
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.LTModel

theorem GlobalTheory.PZ.LTModel.not_ltData_one (z : ℕ → Om 2) : ¬ LTData Kb 1 2 z := by sorry
