-- Prove2me | Theorems.hex_a0.hex_58.Thm_P2M_GlobalTheory_Amp_NormGram_herm_inv__5844d7fe8e5e
-- name    : P2M_GlobalTheory_Amp_NormGram_herm_inv__5844d7fe8e5e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:05:14.736149+00:00
-- url     : https://prove2.me/theorems/a0581afa-965d-5086-bc02-a1f72dc3f04a
-- title:
--   P2 M Global Theory Amp Norm Gram herm inv  5844d7fe8e5e: P2 M Global Theory Amp Norm Gram herm inv  5844d7fe8e5e
-- statement:
--   The P2 M Global Theory Amp Norm Gram herm inv  5844d7fe8e5e construction uses the P2 M Global Theory Amp Norm Gram herm inv  5844d7fe8e5e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TwoFlagsGramNumberNormalFormEqGramProjection.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TwoFlagsGramNumberNormalFormEqGramProjection.lean#L79-L81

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

theorem P2M_GlobalTheory_Amp_NormGram_herm_inv__5844d7fe8e5e {g : Mat k r} (hg : g ∈ GG k r) (v w : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) (g⁻¹ *ᵥ v) w = herm (Hpk k r) v (g *ᵥ w) := by sorry

alias «GlobalTheory».«Amp».«NormGram».«herm_inv'» := P2M_GlobalTheory_Amp_NormGram_herm_inv__5844d7fe8e5e
