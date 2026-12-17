-- Prove2me | Theorems.hex_90.hex_8d.Thm_GlobalTheory_T_abs_coeff_le_of_homogeneous_torus_bound
-- name    : GlobalTheory.T.abs_coeff_le_of_homogeneous_torus_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:39:28.613492+00:00
-- url     : https://prove2.me/theorems/908da448-064b-51ba-9d77-d47bded742c3
-- title:
--   T: abs coeff le of homogeneous torus bound
-- statement:
--   The T construction uses the abs coeff le of homogeneous torus bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsCoeffLeOfHomogeneousTorusBoundStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsCoeffLeOfHomogeneousTorusBoundStatement.lean#L6-L7

import Mathlib
import Definitions.hex_b6.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsCoeffLeOfHomogeneousTorusBound
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_88.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsCoeffLeOfHomogeneousTorusBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MvPolynomial GlobalTheory.HSAmp
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.abs_coeff_le_of_homogeneous_torus_bound : ∀ (D q : ℕ) (T : MvPolynomial (Fin (D + 1)) ℤ) (M : ℝ), T.IsHomogeneous q → (∀ z : Fin (D + 1) → ℂ, z 0 = 1 → (∀ l, ‖z l‖ = 1) → ‖aeval z T‖ ≤ M) → ∀ α, |((coeff α T : ℤ) : ℝ)| ≤ M := by sorry
