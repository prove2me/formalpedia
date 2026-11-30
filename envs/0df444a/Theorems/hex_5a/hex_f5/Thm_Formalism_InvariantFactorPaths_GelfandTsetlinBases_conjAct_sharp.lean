-- Prove2me | Theorems.hex_5a.hex_f5.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_conjAct_sharp
-- name    : Formalism.InvariantFactorPaths.GelfandTsetlinBases.conjAct_sharp
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:39:56.390611+00:00
-- url     : https://prove2.me/theorems/5af5f811-c0cb-460f-b5a4-a0639586c82e
-- title:
--   Gelfand Tsetlin Bases: conj Act sharp
-- statement:
--   The Gelfand Tsetlin Bases construction uses the conj Act sharp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/JacobiPathWeights/JacobiMinorProofs/ExistsSuppOfEvalNe.lean#L182-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/JacobiPathWeights/JacobiMinorProofs/ExistsSuppOfEvalNe.lean#L182-L241

import Mathlib
import Definitions.hex_58.hex_5a.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_StatementE
import Definitions.hex_d0.hex_98.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_JacobiMinorProofs_ExistsSuppOfEvalNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset MvPolynomial
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.GelfandTsetlinBases
variable {ι ζ : Type*} {n : ℕ} {L : Type*} [CommRing L]
variable (isVec : ι → Bool) (S : Set ι) [DecidablePred (· ∈ S)]

theorem Formalism.InvariantFactorPaths.GelfandTsetlinBases.conjAct_sharp {g gi : Matrix (Fin n) (Fin n) L} (h : gi * g = 1) (last : Bool)
    (H : MvPolynomial (LVar ι ζ n) L) :
    conjAct (RingHom.id L) isVec S g gi last (sharpHom isVec S g gi H) = tw isVec S g gi last H := by sorry
