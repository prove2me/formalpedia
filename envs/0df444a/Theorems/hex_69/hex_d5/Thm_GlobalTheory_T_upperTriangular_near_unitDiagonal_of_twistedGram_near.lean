-- Prove2me | Theorems.hex_69.hex_d5.Thm_GlobalTheory_T_upperTriangular_near_unitDiagonal_of_twistedGram_near
-- name    : GlobalTheory.T.upperTriangular_near_unitDiagonal_of_twistedGram_near
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:21:38.522413+00:00
-- url     : https://prove2.me/theorems/69d5c541-46a2-4872-9634-00f021deb69a
-- title:
--   T: upper Triangular near unit Diagonal of twisted Gram near
-- statement:
--   The T construction uses the upper Triangular near unit Diagonal of twisted Gram near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UpperTriangularNearUnitDiagonalOfTwistedGramNearStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UpperTriangularNearUnitDiagonalOfTwistedGramNearStatement.lean#L6-L7

import Mathlib
import Definitions.hex_2a.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpperTriangularNearUnitDiagonalOfTwistedGramNear
import Mathlib
import Definitions.hex_6d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpperTriangularNearUnitDiagonalOfTwistedGramNearStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.upperTriangular_near_unitDiagonal_of_twistedGram_near : ∀ (r : ℕ) (ε : Fin r → ℝ) (b : Matrix (Fin r) (Fin r) ℂ) (δ : ℝ), (∀ a, ε a = 1 ∨ ε a = -1) → 0 ≤ δ → (r : ℝ) * δ ≤ 1 / 100 → (∀ a c : Fin r, c < a → b a c = 0) → (∀ a c : Fin r, ‖(bᵀ * Matrix.diagonal (fun a => ((ε a : ℝ) : ℂ)) * b.map (starRingEnd ℂ)) a c - Matrix.diagonal (fun a => ((ε a : ℝ) : ℂ)) a c‖ ≤ 3 * δ) → (∀ a : Fin r, |‖b a a‖ ^ 2 - 1| ≤ 6 * δ) ∧ ∀ a c : Fin r, a < c → ‖b a c‖ ≤ 6 * δ := by sorry
