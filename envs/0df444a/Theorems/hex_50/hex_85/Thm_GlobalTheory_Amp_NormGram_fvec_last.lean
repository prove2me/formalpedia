-- Prove2me | Theorems.hex_50.hex_85.Thm_GlobalTheory_Amp_NormGram_fvec_last
-- name    : GlobalTheory.Amp.NormGram.fvec_last
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:11:05.431886+00:00
-- url     : https://prove2.me/theorems/5085ce86-d003-536c-8750-8e5162b8c2db
-- title:
--   Norm Gram: fvec last
-- statement:
--   The Norm Gram construction uses the fvec last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TwoFlagsGramNumberNormalFormEqGramProjection.lean#L234-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TwoFlagsGramNumberNormalFormEqGramProjection.lean#L234-L235

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberNormalFormEqGramProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Amp.Rad
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NormGram
variable {k r : ℕ}
variable {z z' : Fin (2 * r + k + 1) → ℂ} {g : Mat k r} {β : Fin r → ℕ}

theorem GlobalTheory.Amp.NormGram.fvec_last (z : Fin (2 * r + k + 1) → ℂ) : fvec k r z (Fin.last r) = z := by sorry
