-- Prove2me | Theorems.hex_7b.hex_34.Thm_GlobalTheory_exists_pos_mul_sq_norm_le_re_of_posDef
-- name    : GlobalTheory.exists_pos_mul_sq_norm_le_re_of_posDef
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:25:41.987798+00:00
-- url     : https://prove2.me/theorems/7b345ef0-5229-5d33-8ae7-10d5b3f3a229
-- title:
--   Global Theory: exists pos mul sq norm le re of pos Def
-- statement:
--   The Global Theory construction uses the exists pos mul sq norm le re of pos Def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PosDefUniformBoundsNearPoint.lean#L34-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PosDefUniformBoundsNearPoint.lean#L34-L72

import Mathlib
import Definitions.hex_cb.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefUniformBoundsNearPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Topology ComplexOrder
open GlobalTheory

theorem GlobalTheory.exists_pos_mul_sq_norm_le_re_of_posDef {n : Type} [Fintype n] (A : Matrix n n ℂ)
    (hA : A.PosDef) : ∃ m : ℝ, 0 < m ∧ ∀ u : n → ℂ, m * ‖u‖ ^ 2 ≤ (star u ⬝ᵥ A *ᵥ u).re := by sorry
