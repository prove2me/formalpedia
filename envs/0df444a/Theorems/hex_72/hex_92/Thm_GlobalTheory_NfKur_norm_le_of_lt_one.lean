-- Prove2me | Theorems.hex_72.hex_92.Thm_GlobalTheory_NfKur_norm_le_of_lt_one
-- name    : GlobalTheory.NfKur.norm_le_of_lt_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:49:37.22211+00:00
-- url     : https://prove2.me/theorems/72920be5-1506-4365-a799-092896259710
-- title:
--   Nf Kur: norm le of lt one
-- statement:
--   The Nf Kur construction uses the norm le of lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnramifiedEmbeddingValues.lean#L87-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnramifiedEmbeddingValues.lean#L87-L99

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

theorem GlobalTheory.NfKur.norm_le_of_lt_one (φ : M →+* ℂ_[l]) (hP : (l : 𝓞 M) ∉ primeAt φ ^ 2) (x : M) (hx : ‖φ x‖ < 1) :
    ‖φ x‖ ≤ ‖(l : ℂ_[l])‖ := by sorry
