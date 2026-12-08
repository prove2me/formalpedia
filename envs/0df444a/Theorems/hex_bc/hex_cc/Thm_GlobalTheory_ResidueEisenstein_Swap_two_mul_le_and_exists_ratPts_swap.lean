-- Prove2me | Theorems.hex_bc.hex_cc.Thm_GlobalTheory_ResidueEisenstein_Swap_two_mul_le_and_exists_ratPts_swap
-- name    : GlobalTheory.ResidueEisenstein.Swap.two_mul_le_and_exists_ratPts_swap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T06:06:36.732026+00:00
-- url     : https://prove2.me/theorems/bccc1ab4-7e6d-540c-b407-311eb4335ec0
-- title:
--   Swap: two mul le and exists rat Pts swap
-- statement:
--   The Swap construction uses the two mul le and exists rat Pts swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameRankLeAndExistsRationalSwap.lean#L14-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameRankLeAndExistsRationalSwap.lean#L14-L79

import Mathlib
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_39.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLeAndExistsRatPtsSwap
import Definitions.hex_7a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameRankLeAndExistsRationalSwap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ResidueEisenstein GlobalTheory.ResidueEisenstein.Swap
open GlobalTheory.ResLine.Swap

theorem GlobalTheory.ResidueEisenstein.Swap.two_mul_le_and_exists_ratPts_swap : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E),
    IsCMExt F E σ → IsHermND σ J → IsWittFrame σ J X Y →
    2 * (r + 1) ≤ n ∧ ∃ w ∈ ratPts σ J, (matHom _ σ J w).1 * adMat F Y = adMat F X ∧
      (matHom _ σ J w).1 * adMat F X = adMat F Y := by sorry
