-- Prove2me | Theorems.hex_cd.hex_47.Thm_GlobalTheory_T_mem_range_coeffTensorAinf_of_frobenius_eq_matrix_mul
-- name    : GlobalTheory.T.mem_range_coeffTensorAinf_of_frobenius_eq_matrix_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:19:41.159665+00:00
-- url     : https://prove2.me/theorems/cd477ff9-9f61-5769-aee6-01aab9f7094e
-- title:
--   T: mem range coeff Tensor Ainf of frobenius eq matrix mul
-- statement:
--   The T construction uses the mem range coeff Tensor Ainf of frobenius eq matrix mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeCoeffTensorAinfOfFrobeniusEqMatrixMulStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeCoeffTensorAinfOfFrobeniusEqMatrixMulStatement.lean#L6-L7

import Mathlib
import Definitions.hex_6b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeCoeffTensorAinfOfFrobeniusEqMatrixMul
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_b1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeCoeffTensorAinfOfFrobeniusEqMatrixMulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_range_coeffTensorAinf_of_frobenius_eq_matrix_mul : ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] {n : Type} [Fintype n] (v : n → OW l O) (Y : Matrix n n (OA l O)), (∀ i, frobOW l O (v i) = (Y.map (inclO l O) *ᵥ v) i) → ∀ i, v i ∈ (inclO l O).range := by sorry
