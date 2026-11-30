-- Prove2me | Theorems.hex_d1.hex_9f.Thm_GlobalTheory_T_degW_blattner_le_of_blattnerCone
-- name    : GlobalTheory.T.degW_blattner_le_of_blattnerCone
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:57:21.965318+00:00
-- url     : https://prove2.me/theorems/d19f7997-6bab-53c1-a325-0248551eb484
-- title:
--   T: deg W blattner le of blattner Cone
-- statement:
--   The T construction uses the deg W blattner le of blattner Cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegWBlattnerLeOfBlattnerConeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegWBlattnerLeOfBlattnerConeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_88.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegWBlattnerLeOfBlattnerCone
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_9b.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegWBlattnerLeOfBlattnerConeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.degW_blattner_le_of_blattnerCone : ∀ (p q : ℕ) (M : GKMod p q) (lam : Ix p q → ℚ) (c θ : ℚ), ConeTypes M lam → (∀ a, (θ < lam a → 0 ≤ shiftNu c (blattner lam) a) ∧ (lam a ≤ θ → shiftNu c (blattner lam) a ≤ 0)) → ∀ μ v, IsHW M.act μ v → degW c (blattner lam) ≤ degW c μ := by sorry
