-- Prove2me | Theorems.hex_95.hex_43.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_val_smul_le
-- name    : Formalism.InvariantFactorPaths.GelfandTsetlinBases.val_smul_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:35:42.423151+00:00
-- url     : https://prove2.me/theorems/95438984-2ded-49d0-a365-f2a6ced17268
-- title:
--   Gelfand Tsetlin Bases: val smul le
-- statement:
--   The Gelfand Tsetlin Bases construction uses the val smul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/JacobiPathWeights/JacobiMinorProofs/ExistsSuppOfEvalNe.lean#L434-L438
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/JacobiPathWeights/JacobiMinorProofs/ExistsSuppOfEvalNe.lean#L434-L438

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
variable {ι ζ : Type*} {n : ℕ} {k : Type*} [Field k] (isVec : ι → Bool) (S : Set ι) [DecidablePred (· ∈ S)]

theorem Formalism.InvariantFactorPaths.GelfandTsetlinBases.val_smul_le (θ : WithTop ℤ) (c : k) (G : MvPolynomial (LVar ι ζ n) k) (h : θ ≤ valS isVec S G) :
    θ ≤ valS isVec S (c • G) := by sorry
