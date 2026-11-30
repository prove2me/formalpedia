-- Prove2me | Theorems.hex_91.hex_97.Thm_GlobalTheory_GaugeSubLip_uMat_inv
-- name    : GlobalTheory.GaugeSubLip.uMat_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:12:33.127065+00:00
-- url     : https://prove2.me/theorems/91977309-277e-4018-bab2-60eaab6ad1bd
-- title:
--   Gauge Sub Lip: u Mat inv
-- statement:
--   The Gauge Sub Lip construction uses the u Mat inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitarySubgroupChartAlmostIsometricNearOne.lean#L89-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitarySubgroupChartAlmostIsometricNearOne.lean#L89-L94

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

theorem GlobalTheory.GaugeSubLip.uMat_inv (g : UJ ε) : uMat g⁻¹ = Jm ε * (uMat g)ᴴ * Jm ε := by sorry
