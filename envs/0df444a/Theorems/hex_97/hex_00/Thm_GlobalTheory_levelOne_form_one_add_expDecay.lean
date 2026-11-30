-- Prove2me | Theorems.hex_97.hex_00.Thm_GlobalTheory_levelOne_form_one_add_expDecay
-- name    : GlobalTheory.levelOne_form_one_add_expDecay
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:33:45.114535+00:00
-- url     : https://prove2.me/theorems/97009eca-45df-4b19-b51b-c8aadbd3faf2
-- title:
--   Global Theory: level One form one add exp Decay
-- statement:
--   The Global Theory construction uses the level One form one add exp Decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLevelOneFormOneAddExpDecay.lean#L9-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLevelOneFormOneAddExpDecay.lean#L9-L27

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelOneFormOneAddExpDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory

theorem GlobalTheory.levelOne_form_one_add_expDecay :
    ∀ d : ℤ, 4 ≤ d → Even d → ∃ e : ℍ → ℂ, IsMF ⊤ d e ∧
      (fun τ : ℍ => e τ - 1) =O[atImInfty] fun τ : ℍ => Real.exp (-2 * Real.pi * τ.im) := by sorry
