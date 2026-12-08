-- Prove2me | Theorems.hex_d4.hex_59.Thm_GlobalTheory_T_wittFrame_rank_le_and_exists_rational_swap
-- name    : GlobalTheory.T.wittFrame_rank_le_and_exists_rational_swap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T07:14:50.030242+00:00
-- url     : https://prove2.me/theorems/d45987c1-170b-5dd9-9360-39cdb1acc46b
-- title:
--   T: witt Frame rank le and exists rational swap
-- statement:
--   The T construction uses the witt Frame rank le and exists rational swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameRankLeAndExistsRationalSwapStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameRankLeAndExistsRationalSwapStatement.lean#L8-L9

import Mathlib
import Definitions.hex_7a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameRankLeAndExistsRationalSwap
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_de.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameRankLeAndExistsRationalSwapStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.wittFrame_rank_le_and_exists_rational_swap : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E), IsCMExt F E σ → IsHermND σ J → IsWittFrame σ J X Y → 2 * (r + 1) ≤ n ∧ ∃ w ∈ ratPts σ J, (matHom _ σ J w).1 * adMat F Y = adMat F X ∧ (matHom _ σ J w).1 * adMat F X = adMat F Y := by sorry
