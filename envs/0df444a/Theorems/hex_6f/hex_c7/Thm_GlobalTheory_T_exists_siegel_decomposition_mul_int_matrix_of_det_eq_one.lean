-- Prove2me | Theorems.hex_6f.hex_c7.Thm_GlobalTheory_T_exists_siegel_decomposition_mul_int_matrix_of_det_eq_one
-- name    : GlobalTheory.T.exists_siegel_decomposition_mul_int_matrix_of_det_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:08:02.062533+00:00
-- url     : https://prove2.me/theorems/6fc71b11-97ab-4db8-9250-99855152267f
-- title:
--   T: exists siegel decomposition mul int matrix of det eq one
-- statement:
--   The T construction uses the exists siegel decomposition mul int matrix of det eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/SiegelCoverStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/SiegelCoverStatement.lean#L7-L8

import Mathlib
import Definitions.hex_29.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SiegelCover
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_5b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SiegelCoverStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_siegel_decomposition_mul_int_matrix_of_det_eq_one : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [LinearOrder ι], ∃ C : ℝ, ∀ g : Matrix ι ι ℝ, g.det = 1 → ∃ γ : Matrix ι ι ℤ, γ.det = 1 ∧ ∃ k a n, IsSiegel C k a n ∧ g * γ.map (Int.cast : ℤ → ℝ) = k * diagonal a * n := by sorry
