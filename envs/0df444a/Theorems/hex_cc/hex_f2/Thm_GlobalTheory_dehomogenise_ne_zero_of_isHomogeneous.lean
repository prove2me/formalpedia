-- Prove2me | Theorems.hex_cc.hex_f2.Thm_GlobalTheory_dehomogenise_ne_zero_of_isHomogeneous
-- name    : GlobalTheory.dehomogenise_ne_zero_of_isHomogeneous
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T02:53:08.742359+00:00
-- url     : https://prove2.me/theorems/ccf2d43b-943b-5901-acc4-a7de74654d52
-- title:
--   Global Theory: dehomogenise ne zero of is Homogeneous
-- statement:
--   The Global Theory construction uses the dehomogenise ne zero of is Homogeneous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsCoordsNoHomogeneousRelationGenericHyperpla.lean#L45-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsCoordsNoHomogeneousRelationGenericHyperpla.lean#L45-L58

import Mathlib
import Definitions.hex_97.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsAlgebraicIndependentRatiosOfGenericZero
import Definitions.hex_83.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsCoordsNoHomogeneousRelationGenericHyperpla
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open MvPolynomial

theorem GlobalTheory.dehomogenise_ne_zero_of_isHomogeneous {K : Type} [Field K]
    {m : ℕ} {Q : MvPolynomial (Fin (m + 1)) K} {d : ℕ} (hQ : Q.IsHomogeneous d) (h0 : Q ≠ 0) :
    aeval (Fin.cons 1 X : Fin (m + 1) → MvPolynomial (Fin m) K) Q ≠ 0 := by sorry
