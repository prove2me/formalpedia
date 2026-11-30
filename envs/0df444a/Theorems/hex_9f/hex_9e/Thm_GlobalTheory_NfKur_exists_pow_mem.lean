-- Prove2me | Theorems.hex_9f.hex_9e.Thm_GlobalTheory_NfKur_exists_pow_mem
-- name    : GlobalTheory.NfKur.exists_pow_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:48:57.305792+00:00
-- url     : https://prove2.me/theorems/9f9ee17b-df66-4bf7-a2a8-06f61efd4169
-- title:
--   Nf Kur: exists pow mem
-- statement:
--   The Nf Kur construction uses the exists pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnramifiedEmbeddingValues.lean#L101-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnramifiedEmbeddingValues.lean#L101-L115

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_50.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedSubfieldCriterionStatement
import Definitions.hex_9f.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedEmbeddingValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM NumberField
noncomputable section
open GlobalTheory GlobalTheory.NfKur
variable {M : Type} [Field M] [NumberField M] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.NfKur.exists_pow_mem (P : Ideal (𝓞 M)) [hP : P.IsPrime] (h0 : P ≠ ⊥) (hl : (l : 𝓞 M) ∈ P) :
    ∃ N : ℕ, 0 < N ∧ ∀ s n : 𝓞 M, s ∉ P → n ^ (l ^ N) - s ^ (l ^ N - 1) * n ∈ P := by sorry
