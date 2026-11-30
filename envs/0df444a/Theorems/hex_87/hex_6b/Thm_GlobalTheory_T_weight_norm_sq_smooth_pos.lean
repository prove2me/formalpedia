-- Prove2me | Theorems.hex_87.hex_6b.Thm_GlobalTheory_T_weight_norm_sq_smooth_pos
-- name    : GlobalTheory.T.weight_norm_sq_smooth_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:03:06.470333+00:00
-- url     : https://prove2.me/theorems/876be7ef-1ab5-502d-b4f1-34731c264f06
-- title:
--   T: weight norm sq smooth pos
-- statement:
--   The T construction uses the weight norm sq smooth pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightNormSqSmoothPosStatement.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightNormSqSmoothPosStatement.lean#L8-L14

import Mathlib
import Definitions.hex_df.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightNormSqSmoothPos
import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_d2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightNormSqSmoothPosStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weight_norm_sq_smooth_pos : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ E] (ι : Type) [Fintype ι] (n : ℕ) (U : Set (ι → ℂ))
    (H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ) (Y : Set E) (π : E → ι → ℂ)
    (A : E → Matrix (Fin n) (Fin n) ℂ),
    IsPosFrame U H → IsFlagFamily Y U π A → ∀ y ∈ Y, ∀ lam : Fin n → ℝ,
      ContDiffAt ℝ 2 (weightNormSq H π A lam) y ∧ 0 < weightNormSq H π A lam y := by sorry
