-- Prove2me | Theorems.hex_84.hex_8f.Thm_GlobalTheory_TransConstForm_conjS_apply
-- name    : GlobalTheory.TransConstForm.conjS_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:58:20.841089+00:00
-- url     : https://prove2.me/theorems/848f527f-cbfe-5d4c-b748-807923144aa1
-- title:
--   Trans Const Form: conj S apply
-- statement:
--   The Trans Const Form construction uses the conj S apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationInvariantFormConstL2.lean#L29-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationInvariantFormConstL2.lean#L29-L29

import Mathlib
import Definitions.hex_d7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationInvariantSchwartzUnique
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
import Definitions.hex_a8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzCompactSupportDenseStatement
import Definitions.hex_47.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzPairingContinuousFunctionalStatement
import Definitions.hex_bd.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealCompactPartitionUnityStatement
import Definitions.hex_d7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationIsometrySchwartzOperatorStatement
import Definitions.hex_31.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationInvariantFormConstL2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped SchwartzMap
noncomputable section
open GlobalTheory GlobalTheory.TransConstForm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem GlobalTheory.TransConstForm.conjS_apply (f : 𝓢(V, ℂ)) (x : V) : conjS f x = starRingEnd ℂ (f x) := by sorry
