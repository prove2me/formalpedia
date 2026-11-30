-- Prove2me | Theorems.hex_a9.hex_aa.Thm_GlobalTheory_T_sum_norm_sq_orthonormal_le_hilbertSchmidt
-- name    : GlobalTheory.T.sum_norm_sq_orthonormal_le_hilbertSchmidt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:50:05.882954+00:00
-- url     : https://prove2.me/theorems/a9aa12b0-7979-5f48-b27b-90b57757edb0
-- title:
--   T: sum norm sq orthonormal le hilbert Schmidt
-- statement:
--   The T construction uses the sum norm sq orthonormal le hilbert Schmidt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SumNormSqOrthonormalLeHilbertSchmidtStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SumNormSqOrthonormalLeHilbertSchmidtStatement.lean#L7-L8

import Mathlib
import Definitions.hex_63.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumNormSqOrthonormalLeHilbertSchmidt
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_fb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumNormSqOrthonormalLeHilbertSchmidtStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sum_norm_sq_orthonormal_le_hilbertSchmidt : ∀ {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (A : V →L[ℂ] H) {ι : Type} [Fintype ι] (v : ι → V), Orthonormal ℂ v → ∑ i, ‖A (v i)‖ ^ 2 ≤ hsNormSq A := by sorry
