-- Prove2me | Theorems.hex_bf.hex_3e.Thm_GlobalTheory_SUWt_star_mul_self_of_norm
-- name    : GlobalTheory.SUWt.star_mul_self_of_norm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:44:02.641825+00:00
-- url     : https://prove2.me/theorems/bf3e01c4-7465-5a40-8ca5-8d56f427bd61
-- title:
--   SUWt: star mul self of norm
-- statement:
--   The SUWt construction uses the star mul self of norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeightsOfExtension.lean#L64-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeightsOfExtension.lean#L64-L65

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_21.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightsOfExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SUWt
variable {n : ℕ}

theorem GlobalTheory.SUWt.star_mul_self_of_norm {w : ℂ} (h : ‖w‖ = 1) : star w * w = 1 := by sorry
