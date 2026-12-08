-- Prove2me | Theorems.hex_4c.hex_f7.Thm_GlobalTheory_T_lieDerivative_le_of_bound_on_finiteDirections
-- name    : GlobalTheory.T.lieDerivative_le_of_bound_on_finiteDirections
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T02:47:24.322147+00:00
-- url     : https://prove2.me/theorems/4cf7793e-ba0c-55d1-8151-c2c2cf3a6889
-- title:
--   T: lie Derivative le of bound on finite Directions
-- statement:
--   The T construction uses the lie Derivative le of bound on finite Directions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieDerivativeLeOfBoundOnFiniteDirectionsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieDerivativeLeOfBoundOnFiniteDirectionsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_1d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeLeOfBoundOnFiniteDirections
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_32.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeLeOfBoundOnFiniteDirectionsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lieDerivative_le_of_bound_on_finiteDirections : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), ∃ (B : Finset (Lie E a)) (C : ℝ), 0 ≤ C ∧ ∀ (ψ : GA E a → ℂ) (g : GA E a) (X : Lie E a) (M : ℝ), (∀ Y ∈ B, ‖lieD Y ψ g‖ ≤ M) → 0 ≤ M → ‖lieD X ψ g‖ ≤ C * ‖X‖ * M := by sorry
