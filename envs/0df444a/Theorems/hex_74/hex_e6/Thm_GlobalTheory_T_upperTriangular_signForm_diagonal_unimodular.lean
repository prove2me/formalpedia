-- Prove2me | Theorems.hex_74.hex_e6.Thm_GlobalTheory_T_upperTriangular_signForm_diagonal_unimodular
-- name    : GlobalTheory.T.upperTriangular_signForm_diagonal_unimodular
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:32:21.084867+00:00
-- url     : https://prove2.me/theorems/74e61299-504a-4544-9143-dd5ecc83d90a
-- title:
--   T: upper Triangular sign Form diagonal unimodular
-- statement:
--   The T construction uses the upper Triangular sign Form diagonal unimodular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UpperTriangularSignFormDiagonalUnimodularStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UpperTriangularSignFormDiagonalUnimodularStatement.lean#L8-L9

import Mathlib
import Definitions.hex_45.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpperTriangularSignFormDiagonalUnimodular
import Mathlib
import Definitions.hex_94.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetOfIsOrth
import Definitions.hex_6b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpperTriangularSignFormDiagonalUnimodularStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Filter Topology GlobalTheory.SUVol GlobalTheory.RiemConst ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.TorusFrame
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.upperTriangular_signForm_diagonal_unimodular : ∀ (r : ℕ) (b : Matrix (Fin r) (Fin r) ℂ) (s : Fin r → ℝ), (∀ a, s a = 1 ∨ s a = -1) → IsUnit b.det → (∀ a c : Fin r, c < a → b a c = 0) → bᵀ * diagonal (fun a => (s a : ℂ)) * b.map (starRingEnd ℂ) = diagonal (fun a => (s a : ℂ)) → (∀ a c : Fin r, a ≠ c → b a c = 0) ∧ ∀ a, ‖b a a‖ = 1 := by sorry
