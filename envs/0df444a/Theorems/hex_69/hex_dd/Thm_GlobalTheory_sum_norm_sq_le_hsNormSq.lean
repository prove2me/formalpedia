-- Prove2me | Theorems.hex_69.hex_dd.Thm_GlobalTheory_sum_norm_sq_le_hsNormSq
-- name    : GlobalTheory.sum_norm_sq_le_hsNormSq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T03:51:38.189274+00:00
-- url     : https://prove2.me/theorems/69dddf24-ff35-4ff2-bfd4-5cf41db69af2
-- title:
--   Global Theory: sum norm sq le hs Norm Sq
-- statement:
--   The Global Theory construction uses the sum norm sq le hs Norm Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SumNormSqOrthonormalLeHilbertSchmidt.lean#L17-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SumNormSqOrthonormalLeHilbertSchmidt.lean#L17-L41

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_63.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumNormSqOrthonormalLeHilbertSchmidt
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
open GlobalTheory

theorem GlobalTheory.sum_norm_sq_le_hsNormSq {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (A : V →L[ℂ] H) {ι : Type} [Fintype ι] (v : ι → V) (hv : Orthonormal ℂ v) :
    ∑ i, ‖A (v i)‖ ^ 2 ≤ hsNormSq A := by sorry
