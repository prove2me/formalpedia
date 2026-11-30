-- Prove2me | Theorems.hex_82.hex_c5.Thm_GlobalTheory_ThA_qminorOp_eq_qdetOp_of_val
-- name    : GlobalTheory.ThA.qminorOp_eq_qdetOp_of_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:57:43.379272+00:00
-- url     : https://prove2.me/theorems/82c5b5a8-2ea4-5d53-b8a6-acb49c14f6d8
-- title:
--   Th A: qminor Op eq qdet Op of val
-- statement:
--   The Th A construction uses the qminor Op eq qdet Op of val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CentredCapelliOperatorFormsAgree.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CentredCapelliOperatorFormsAgree.lean#L9-L16

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_af.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CentredCapelliOperatorFormsAgree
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
open GlobalTheory GlobalTheory.ThA

theorem GlobalTheory.ThA.qminorOp_eq_qdetOp_of_val {n t : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Eop : Fin n → Fin n → (Matrix (Fin n) (Fin n) ℂ → E) → (Matrix (Fin n) (Fin n) ℂ → E))
    (h : t = n) (p : Fin t → Fin n) (hp : ∀ j, (p j).val = j.val) (u : ℂ)
    (f : Matrix (Fin n) (Fin n) ℂ → E) : qminorOp Eop p p u f = qdetOp Eop u f := by sorry
