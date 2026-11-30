-- Prove2me | Theorems.hex_73.hex_58.Thm_GlobalTheory_K4_isIntegral_map_of_map_range
-- name    : GlobalTheory.K4.isIntegral_map_of_map_range
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:15:53.344766+00:00
-- url     : https://prove2.me/theorems/7358dccc-568e-5f6a-a342-40140aafa35f
-- title:
--   K4: is Integral map of map range
-- statement:
--   The K4 construction uses the is Integral map of map range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMapConstEqOfIsAlgClosed.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMapConstEqOfIsAlgClosed.lean#L23-L34

import Mathlib
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
import Definitions.hex_7e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapConstEqOfIsAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open Polynomial
open GlobalTheory GlobalTheory.K4

theorem GlobalTheory.K4.isIntegral_map_of_map_range {R L : Type} [CommRing R] [Field L] [Algebra R L] (σ : L →+* L)
    (h : ∀ r : R, ∃ r' : R, σ (algebraMap R L r) = algebraMap R L r') {x : L} (hx : IsIntegral R x) :
    IsIntegral R (σ x) := by sorry
