-- Prove2me | Theorems.hex_68.hex_8d.Thm_GlobalTheory_hsNormSq_eq_sum_stdBasis
-- name    : GlobalTheory.hsNormSq_eq_sum_stdBasis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:52:10.632654+00:00
-- url     : https://prove2.me/theorems/688df78a-2d1e-445e-8a46-78ae64a7e593
-- title:
--   Global Theory: hs Norm Sq eq sum std Basis
-- statement:
--   The Global Theory construction uses the hs Norm Sq eq sum std Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SumNormSqOrthonormalLeHilbertSchmidt.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SumNormSqOrthonormalLeHilbertSchmidt.lean#L9-L15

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

theorem GlobalTheory.hsNormSq_eq_sum_stdBasis {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : V →L[ℂ] H) :
    hsNormSq A = ∑ i, ‖A (stdOrthonormalBasis ℂ V i)‖ ^ 2 := by sorry
