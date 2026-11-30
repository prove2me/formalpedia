-- Prove2me | Theorems.hex_d8.hex_e1.Thm_GlobalTheory_SplitCompletion_continuous_of_valued_eq
-- name    : GlobalTheory.SplitCompletion.continuous_of_valued_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:28:58.05764+00:00
-- url     : https://prove2.me/theorems/d8e176b4-4328-5ce4-b7af-fe570567e52b
-- title:
--   Split Completion: continuous of valued eq
-- statement:
--   The Split Completion construction uses the continuous of valued eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsRingEquivSplitPrime.lean#L9-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsRingEquivSplitPrime.lean#L9-L22

import Mathlib
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_08.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousExtension
import Definitions.hex_aa.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRingEquivSplitPrime
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory GlobalTheory.SplitCompletion

theorem GlobalTheory.SplitCompletion.continuous_of_valued_eq {A B Γ : Type*} [Ring A] [Ring B] [LinearOrderedCommGroupWithZero Γ]
    [Valued A Γ] [Valued B Γ] (hs : Function.Surjective (Valued.v : A → Γ)) (f : A →+* B)
    (hf : ∀ x, Valued.v (f x) = Valued.v x) : Continuous f := by sorry
