-- Prove2me | Theorems.hex_cb.hex_49.Thm_GlobalTheory_SUWt_dgm_mem_Kset
-- name    : GlobalTheory.SUWt.dgm_mem_Kset
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:20:31.066891+00:00
-- url     : https://prove2.me/theorems/cb4952f8-2d16-530d-8c0d-acbc6d539784
-- title:
--   SUWt: dgm mem Kset
-- statement:
--   The SUWt construction uses the dgm mem Kset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeightsOfExtension.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeightsOfExtension.lean#L17-L28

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

theorem GlobalTheory.SUWt.dgm_mem_Kset (ε : Fin n → Bool) (θ : Fin n → ℝ) : dgm θ ∈ Kset ε := by sorry
