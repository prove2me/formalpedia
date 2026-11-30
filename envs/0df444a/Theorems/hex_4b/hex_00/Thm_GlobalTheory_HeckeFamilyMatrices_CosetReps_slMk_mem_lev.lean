-- Prove2me | Theorems.hex_4b.hex_00.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_slMk_mem_lev
-- name    : GlobalTheory.HeckeFamilyMatrices.CosetReps.slMk_mem_lev
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:07:19.357133+00:00
-- url     : https://prove2.me/theorems/4b003663-1269-5952-8f41-aae7d3e14009
-- title:
--   Coset Reps: sl Mk mem lev
-- statement:
--   The Coset Reps construction uses the sl Mk mem lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L22-L25

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_38.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDoubleCosetRepsGammaOneGammaZeroLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CosetReps
open Matrix

theorem GlobalTheory.HeckeFamilyMatrices.CosetReps.slMk_mem_lev {N l : ℕ} {a b c d : ℤ} (h : a * d - b * c = 1) (ha : (a : ZMod N) = 1)
    (hd : (d : ZMod N) = 1) (hc : (c : ZMod N) = 0) (hcl : (c : ZMod l) = 0) : slMk a b c d h ∈ Lev N l := by sorry
