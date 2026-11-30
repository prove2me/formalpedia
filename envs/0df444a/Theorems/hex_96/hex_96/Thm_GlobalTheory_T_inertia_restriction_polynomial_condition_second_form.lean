-- Prove2me | Theorems.hex_96.hex_96.Thm_GlobalTheory_T_inertia_restriction_polynomial_condition_second_form
-- name    : GlobalTheory.T.inertia_restriction_polynomial_condition_second_form
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:52:57.856524+00:00
-- url     : https://prove2.me/theorems/96960983-2682-52d9-b07a-b8fb8257acc8
-- title:
--   T: inertia restriction polynomial condition second form
-- statement:
--   The T construction uses the inertia restriction polynomial condition second form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InertiaRestrictionPolynomialConditionSecondFormStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InertiaRestrictionPolynomialConditionSecondFormStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d2.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaRestrictionPolynomialConditionSecondForm
import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_85.hex_83.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentChoiceDepthZero
import Definitions.hex_33.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaRestrictionPolynomialConditionSecondFormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.inertia_restriction_polynomial_condition_second_form : ∀ (D : D7) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (Xs : Set (D.nd.X i)) (S : IdempotentChoiceData D.nd i), GoodR D.nd i r → Formalism.MainNotions.IdempotentChoiceDepthZero.IsOrthogonalIdempotentDecomposition D.nd r ρ π S → π ∈ Xs → ∀ v ∈ D.nd.S i, PolyAt i r Xs π v → ∀ c : Fin D.R.t, resIne i (cocChi i r S Xs c) v = ⊥ := by sorry
