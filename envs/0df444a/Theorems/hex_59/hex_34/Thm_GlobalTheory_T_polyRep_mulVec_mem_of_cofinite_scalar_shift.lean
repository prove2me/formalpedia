-- Prove2me | Theorems.hex_59.hex_34.Thm_GlobalTheory_T_polyRep_mulVec_mem_of_cofinite_scalar_shift
-- name    : GlobalTheory.T.polyRep_mulVec_mem_of_cofinite_scalar_shift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:08:21.713283+00:00
-- url     : https://prove2.me/theorems/5934ac23-e99c-4811-83c6-ecf8024d5ac9
-- title:
--   T: poly Rep mul Vec mem of cofinite scalar shift
-- statement:
--   The T construction uses the poly Rep mul Vec mem of cofinite scalar shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolyRepMulVecMemOfCofiniteScalarShiftStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolyRepMulVecMemOfCofiniteScalarShiftStatement.lean#L7-L8

import Mathlib
import Definitions.hex_fe.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyRepMulVecMemOfCofiniteScalarShift
import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_b0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyRepMulVecMemOfCofiniteScalarShiftStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP NumberField GlobalTheory.AlgWtHW
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.polyRep_mulVec_mem_of_cofinite_scalar_shift : ∀ {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (Φ : GL (Fin n) ℂ → Matrix ι ι ℂ), IsPolyRep Φ → ∀ (S : Submodule ℂ (ι → ℂ)) (v : ι → ℂ) (B : GL (Fin n) ℂ) (F : Set ℂ), F.Finite → (∀ s ∉ F, ∀ C : GL (Fin n) ℂ, C.val = B.val + s • (1 : Matrix (Fin n) (Fin n) ℂ) → Φ C *ᵥ v ∈ S) → Φ B *ᵥ v ∈ S := by sorry
