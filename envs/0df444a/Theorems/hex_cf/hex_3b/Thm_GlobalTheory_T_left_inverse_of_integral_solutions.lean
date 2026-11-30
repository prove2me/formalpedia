-- Prove2me | Theorems.hex_cf.hex_3b.Thm_GlobalTheory_T_left_inverse_of_integral_solutions
-- name    : GlobalTheory.T.left_inverse_of_integral_solutions
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:29:50.558895+00:00
-- url     : https://prove2.me/theorems/cf3b5e07-672b-4dc5-99af-259a9948cad2
-- title:
--   T: left inverse of integral solutions
-- statement:
--   The T construction uses the left inverse of integral solutions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeftInverseOfIntegralSolutionsStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeftInverseOfIntegralSolutionsStatement.lean#L5-L6

import Mathlib
import Definitions.hex_5c.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftInverseOfIntegralSolutions
import Mathlib
import Definitions.hex_79.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftInverseOfIntegralSolutionsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.left_inverse_of_integral_solutions : ∀ (V Fr : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field Fr] [Algebra V Fr] [IsFractionRing V Fr] (n m : ℕ) (A : Matrix (Fin n) (Fin m) V), (∀ (cf : Fin m → Fr) (b : Fin n → V), (A.map (algebraMap V Fr)).mulVec cf = (fun j => algebraMap V Fr (b j)) → ∀ i, ∃ a : V, algebraMap V Fr a = cf i) → ∃ B : Matrix (Fin m) (Fin n) V, B * A = 1 := by sorry
