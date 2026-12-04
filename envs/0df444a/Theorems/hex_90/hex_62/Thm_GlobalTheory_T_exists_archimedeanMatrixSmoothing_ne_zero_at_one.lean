-- Prove2me | Theorems.hex_90.hex_62.Thm_GlobalTheory_T_exists_archimedeanMatrixSmoothing_ne_zero_at_one
-- name    : GlobalTheory.T.exists_archimedeanMatrixSmoothing_ne_zero_at_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:59:55.965208+00:00
-- url     : https://prove2.me/theorems/906272a0-a334-5c13-b184-57637d3facf3
-- title:
--   T: exists archimedean Matrix Smoothing ne zero at one
-- statement:
--   The T construction uses the exists archimedean Matrix Smoothing ne zero at one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsArchimedeanMatrixSmoothingNeZeroAtOneStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsArchimedeanMatrixSmoothingNeZeroAtOneStatement.lean#L8-L9

import Mathlib
import Definitions.hex_3f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanMatrixSmoothingNeZeroAtOne
import Mathlib
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_92.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanMatrixSmoothingNeZeroAtOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.JSW GlobalTheory.JSW.MirCinf MeasureTheory
open scoped FourierTransform ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_archimedeanMatrixSmoothing_ne_zero_at_one : ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (W : GL (Fin n) (Cinf E) → ℂ), Continuous W → W 1 ≠ 0 → ∃ α : (Fin n → Fin n → Cinf E) → ℂ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ {x | IsUnit (Matrix.of x)} ∧ smoothMatInf α W 1 ≠ 0 := by sorry
