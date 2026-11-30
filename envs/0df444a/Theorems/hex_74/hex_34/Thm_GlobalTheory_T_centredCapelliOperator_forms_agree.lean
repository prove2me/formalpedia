-- Prove2me | Theorems.hex_74.hex_34.Thm_GlobalTheory_T_centredCapelliOperator_forms_agree
-- name    : GlobalTheory.T.centredCapelliOperator_forms_agree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:18:54.40936+00:00
-- url     : https://prove2.me/theorems/7434615a-1c8e-5fc6-a63d-7cd9343092a0
-- title:
--   T: centred Capelli Operator forms agree
-- statement:
--   The T construction uses the centred Capelli Operator forms agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CentredCapelliOperatorFormsAgreeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CentredCapelliOperatorFormsAgreeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_af.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CentredCapelliOperatorFormsAgree
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_dd.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CentredCapelliOperatorFormsAgreeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.centredCapelliOperator_forms_agree : ∀ (k r : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (Y : ℂ) (F : B.Mat k r → V), Q.CV k r Y F = PI.CapelliEig.capC (k := k) (r := r) Y F ∧ Q.CV k r Y F = Formalism.MainNotions.S.capC (k := k) (r := r) Y F := by sorry
