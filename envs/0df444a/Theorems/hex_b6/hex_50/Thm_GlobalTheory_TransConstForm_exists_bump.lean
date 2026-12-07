-- Prove2me | Theorems.hex_b6.hex_50.Thm_GlobalTheory_TransConstForm_exists_bump
-- name    : GlobalTheory.TransConstForm.exists_bump
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:58:31.370077+00:00
-- url     : https://prove2.me/theorems/b65071a1-796f-55cc-acb4-16388947e389
-- title:
--   Trans Const Form: exists bump
-- statement:
--   The Trans Const Form construction uses the exists bump property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationInvariantFormConstL2.lean#L48-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationInvariantFormConstL2.lean#L48-L61

import Mathlib
import Definitions.hex_d7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationInvariantSchwartzUnique
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
import Definitions.hex_a8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzCompactSupportDenseStatement
import Definitions.hex_47.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzPairingContinuousFunctionalStatement
import Definitions.hex_bd.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealCompactPartitionUnityStatement
import Definitions.hex_d7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationIsometrySchwartzOperatorStatement
import Definitions.hex_31.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationInvariantFormConstL2
import Theorems.hex_1c.hex_72.Thm_GlobalTheory_LowTypeRestriction_exists_bump
import Theorems.hex_07.hex_f0.Thm_GlobalTheory_Orb_exists_bump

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

theorem GlobalTheory.TransConstForm.exists_bump [FiniteDimensional ℝ V] (K : Set V) (hK : IsCompact K) :
    ∃ χ : 𝓢(V, ℂ), HasCompactSupport (χ : V → ℂ) ∧ (∀ x, starRingEnd ℂ (χ x) = χ x) ∧ ∀ x ∈ K, χ x = 1 := by sorry
