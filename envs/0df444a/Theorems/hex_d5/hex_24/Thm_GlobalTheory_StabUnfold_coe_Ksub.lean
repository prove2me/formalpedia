-- Prove2me | Theorems.hex_d5.hex_24.Thm_GlobalTheory_StabUnfold_coe_Ksub
-- name    : GlobalTheory.StabUnfold.coe_Ksub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:19:15.282543+00:00
-- url     : https://prove2.me/theorems/d524f03d-2753-5d0d-bb12-e1758ede764c
-- title:
--   Stab Unfold: coe Ksub
-- statement:
--   The Stab Unfold construction uses the coe Ksub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsFinEmb.lean#L113-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsFinEmb.lean#L113-L113

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_d5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFinEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.StabUnfold
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean
variable {I : AutInst}

theorem GlobalTheory.StabUnfold.coe_Ksub (I : AutInst) : (Ksub I : Set I.Gf) = I.Kset := by sorry
