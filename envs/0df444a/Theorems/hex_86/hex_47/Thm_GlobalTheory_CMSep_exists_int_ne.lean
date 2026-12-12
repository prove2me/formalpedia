-- Prove2me | Theorems.hex_86.hex_47.Thm_GlobalTheory_CMSep_exists_int_ne
-- name    : GlobalTheory.CMSep.exists_int_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:47:50.134471+00:00
-- url     : https://prove2.me/theorems/86474e50-4bed-5a07-8ad0-51383cb93105
-- title:
--   CMSep: exists int ne
-- statement:
--   The CMSep construction uses the exists int ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeSeparatesEmbeddings.lean#L42-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeSeparatesEmbeddings.lean#L42-L60

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_81.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeSeparatesEmbeddings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CMVal GlobalTheory.LatJet
open GlobalTheory GlobalTheory.CMSep

theorem GlobalTheory.CMSep.exists_int_ne : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (I : Type) (φ : I → E →+* ℂ), IsCMType φ →
    ∀ i k, i ≠ k → ∃ a : 𝓞 (FR E), φ i ((a : FR E) : E) ≠ φ k ((a : FR E) : E) := by sorry
