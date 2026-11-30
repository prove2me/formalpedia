-- Prove2me | Theorems.hex_6d.hex_20.Thm_P2M_GlobalTheory_UnipApprox_frame_cancel__e8d7caf513e3
-- name    : P2M_GlobalTheory_UnipApprox_frame_cancel__e8d7caf513e3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:15:20.271135+00:00
-- url     : https://prove2.me/theorems/6d20f7ab-77fe-566f-845d-e4760962bf8d
-- title:
--   P2 M Global Theory Unip Approx frame cancel  e8d7caf513e3: P2 M Global Theory Unip Approx frame cancel  e8d7caf513e3
-- statement:
--   The P2 M Global Theory Unip Approx frame cancel  e8d7caf513e3 construction uses the P2 M Global Theory Unip Approx frame cancel  e8d7caf513e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StrongApproximationUnitaryUnipotentRadical.lean#L519-L521
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StrongApproximationUnitaryUnipotentRadical.lean#L519-L521

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubring
import Definitions.hex_3d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationUnitaryUnipotentRadical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix NumberField Topology Filter
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UnipApprox
open Formalism.UG
variable (I : AutInst)

theorem P2M_GlobalTheory_UnipApprox_frame_cancel__e8d7caf513e3 (v) (m : Matrix (Fin I.n) (Fin I.n) ℂ) :
    I.P v * ((I.P v)⁻¹ * m * I.P v) * (I.P v)⁻¹ = m := by sorry

alias «GlobalTheory».«UnipApprox».«frame_cancel'» := P2M_GlobalTheory_UnipApprox_frame_cancel__e8d7caf513e3
