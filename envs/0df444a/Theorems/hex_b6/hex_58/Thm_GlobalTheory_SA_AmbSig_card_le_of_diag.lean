-- Prove2me | Theorems.hex_b6.hex_58.Thm_GlobalTheory_SA_AmbSig_card_le_of_diag
-- name    : GlobalTheory.SA.AmbSig.card_le_of_diag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:41:49.474661+00:00
-- url     : https://prove2.me/theorems/b658dd91-ef9a-53bc-9a0b-be9340f99e02
-- title:
--   Amb Sig: card le of diag
-- statement:
--   The Amb Sig construction uses the card le of diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardLeOfDiag.lean#L12-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardLeOfDiag.lean#L12-L50

import Mathlib
import Definitions.hex_0b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CmStarOfIsCMUnram
import Definitions.hex_0f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsRest
import Definitions.hex_8c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsOrthogonalBasisDotProductApplyEq
import Definitions.hex_5d.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLeOfDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions
open GlobalTheory GlobalTheory.SA GlobalTheory.SA.AmbSig
open Matrix Module

theorem GlobalTheory.SA.AmbSig.card_le_of_diag {p q d : ℕ} (N : Matrix (Fin p ⊕ Fin q) (Fin d) ℂ) (δ : Fin d → ℂ)
    (hδ : ∀ j, (δ j).re ≤ 0) (hN : Nᴴ * Formalism.UG.Jpq p q * N = diagonal δ)
    (hinj : ∀ c, N *ᵥ c = 0 → c = 0) : d ≤ q := by sorry
