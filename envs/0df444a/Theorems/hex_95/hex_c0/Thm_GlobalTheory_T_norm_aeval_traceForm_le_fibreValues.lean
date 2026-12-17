-- Prove2me | Theorems.hex_95.hex_c0.Thm_GlobalTheory_T_norm_aeval_traceForm_le_fibreValues
-- name    : GlobalTheory.T.norm_aeval_traceForm_le_fibreValues
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:19:42.266572+00:00
-- url     : https://prove2.me/theorems/95c0b7ec-b4df-58d2-8a25-5a635ebe9abd
-- title:
--   T: norm aeval trace Form le fibre Values
-- statement:
--   The T construction uses the norm aeval trace Form le fibre Values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormAevalTraceFormLeFibreValuesStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormAevalTraceFormLeFibreValuesStatement.lean#L6-L7

import Mathlib
import Definitions.hex_82.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormAevalTraceFormLeFibreValues
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_30.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormAevalTraceFormLeFibreValuesStatement
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.T.norm_aeval_traceForm_le_fibreValues : ∀ (K : Type) [Field K] [CharZero K] (D : ℕ) (x : Fin (D + 1) → K), (∀ j, x j ≠ 0) → AlgebraicIndependent ℤ (fun j : Fin D => x j.succ / x 0) → FiniteDimensional (ratF x) K → ∀ (B : Subring K) (hB : ∀ l, x l / x 0 ∈ B), (∀ b ∈ B, IsIntegral (ratR x 0) b) → ∀ (w : B) (T : MvPolynomial (Fin (D + 1)) ℤ), (Algebra.trace (ratF x) K (w : K) : K) = aeval (fun l => x l / x 0) T → ∀ (z : Fin (D + 1) → ℂ) (M : ℝ), z 0 = 1 → (∀ φ : B →+* ℂ, (∀ l, φ ⟨x l / x 0, hB l⟩ = z l) → ‖φ w‖ ≤ M) → ‖aeval z T‖ ≤ Module.finrank (ratF x) K * M := by sorry
