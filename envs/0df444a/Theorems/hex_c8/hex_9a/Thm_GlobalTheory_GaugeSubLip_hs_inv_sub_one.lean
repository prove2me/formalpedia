-- Prove2me | Theorems.hex_c8.hex_9a.Thm_GlobalTheory_GaugeSubLip_hs_inv_sub_one
-- name    : GlobalTheory.GaugeSubLip.hs_inv_sub_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:55:13.506646+00:00
-- url     : https://prove2.me/theorems/c89a3d0c-29a8-52be-a6fa-de065e7c19f4
-- title:
--   Gauge Sub Lip: hs inv sub one
-- statement:
--   The Gauge Sub Lip construction uses the hs inv sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitarySubgroupChartAlmostIsometricNearOne.lean#L96-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitarySubgroupChartAlmostIsometricNearOne.lean#L96-L106

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvSubOneMem
import Definitions.hex_00.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitarySubgroupChartAlmostIsometricNearOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.GaugeSubLip
open Formalism.REAL GlobalTheory.GaugeSubLoc
variable {n d : ℕ}
variable {ε : Fin n → Bool}

theorem GlobalTheory.GaugeSubLip.hs_inv_sub_one (g : UJ ε) : hs (uMat g⁻¹ - 1) = hs (uMat g - 1) := by sorry
