-- Prove2me | Theorems.hex_4e.hex_c8.Thm_GlobalTheory_Compare_TeichmullerRoots_exists_exponent
-- name    : GlobalTheory.Compare.TeichmullerRoots.exists_exponent
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:58:35.176146+00:00
-- url     : https://prove2.me/theorems/4ec82d21-1a10-5c10-84ba-cb0e20549ebe
-- title:
--   Teichmuller Roots: exists exponent
-- statement:
--   The Teichmuller Roots construction uses the exists exponent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TeichmullerRoots.lean#L155-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TeichmullerRoots.lean#L155-L163

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_49.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_FactorSeriesSupport
import Definitions.hex_41.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TeichmullerRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.Compare GlobalTheory.Compare.TeichmullerRoots
open Formalism.BasicNotions Formalism.CyclotomicNorms GlobalTheory.IndefiniteRowSideFullHecke.FactorSeriesSupport

theorem GlobalTheory.Compare.TeichmullerRoots.exists_exponent (α : ℂ ≃+* ℂ) {M : ℕ} (hM : M ≠ 0) :
    ∃ a : ℤ, ∀ ζ : ℂ, ζ ^ M = 1 → α ζ = ζ ^ a := by sorry
