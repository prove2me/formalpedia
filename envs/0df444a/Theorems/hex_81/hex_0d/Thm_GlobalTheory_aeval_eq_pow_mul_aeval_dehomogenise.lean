-- Prove2me | Theorems.hex_81.hex_0d.Thm_GlobalTheory_aeval_eq_pow_mul_aeval_dehomogenise
-- name    : GlobalTheory.aeval_eq_pow_mul_aeval_dehomogenise
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T01:29:56.969775+00:00
-- url     : https://prove2.me/theorems/810d890b-198a-4369-8515-690e2a2edc35
-- title:
--   Global Theory: aeval eq pow mul aeval dehomogenise
-- statement:
--   The Global Theory construction uses the aeval eq pow mul aeval dehomogenise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsCoordsNoHomogeneousRelationGenericHyperpla.lean#L23-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsCoordsNoHomogeneousRelationGenericHyperpla.lean#L23-L41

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

theorem GlobalTheory.aeval_eq_pow_mul_aeval_dehomogenise {K L : Type} [CommRing K] [Field L] [Algebra K L]
    {m : ℕ} {Q : MvPolynomial (Fin (m + 1)) K} {d : ℕ} (hQ : Q.IsHomogeneous d)
    (x : Fin (m + 1) → L) (hx : x 0 ≠ 0) :
    aeval x Q = x 0 ^ d * aeval (fun a : Fin m => x a.succ / x 0)
      (aeval (Fin.cons 1 X : Fin (m + 1) → MvPolynomial (Fin m) K) Q) := by sorry
