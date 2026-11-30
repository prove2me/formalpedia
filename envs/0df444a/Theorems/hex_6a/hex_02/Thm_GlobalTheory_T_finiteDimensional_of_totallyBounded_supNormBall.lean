-- Prove2me | Theorems.hex_6a.hex_02.Thm_GlobalTheory_T_finiteDimensional_of_totallyBounded_supNormBall
-- name    : GlobalTheory.T.finiteDimensional_of_totallyBounded_supNormBall
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:07:08.157871+00:00
-- url     : https://prove2.me/theorems/6a02b76f-8ea2-5d6a-9ed3-265db1ec6d29
-- title:
--   T: finite Dimensional of totally Bounded sup Norm Ball
-- statement:
--   The T construction uses the finite Dimensional of totally Bounded sup Norm Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalOfTotallyBoundedSupNormBallStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalOfTotallyBoundedSupNormBallStatement.lean#L6-L7

import Mathlib
import Definitions.hex_da.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalOfTotallyBoundedSupNormBall
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_30.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalOfTotallyBoundedSupNormBallStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finiteDimensional_of_totallyBounded_supNormBall : ∀ (T : Type) (V : Submodule ℂ (T → ℂ)) (B : Set T), (∀ φ ∈ V, (∀ x ∈ B, φ x = 0) → φ = 0) → (∀ φ ∈ V, ∃ M : ℝ, ∀ x ∈ B, ‖φ x‖ ≤ M) → (∀ ε : ℝ, 0 < ε → ∃ F : Finset (T → ℂ), ∀ φ ∈ V, (∀ x ∈ B, ‖φ x‖ ≤ 1) → ∃ ψ ∈ F, ∀ x ∈ B, ‖φ x - ψ x‖ ≤ ε) → FiniteDimensional ℂ V := by sorry
