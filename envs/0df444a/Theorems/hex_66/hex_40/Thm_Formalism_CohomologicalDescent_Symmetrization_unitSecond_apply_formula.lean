-- Prove2me | Theorems.hex_66.hex_40.Thm_Formalism_CohomologicalDescent_Symmetrization_unitSecond_apply_formula
-- name    : Formalism.CohomologicalDescent.Symmetrization.unitSecond_apply_formula
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:11:51.136602+00:00
-- url     : https://prove2.me/theorems/664090a1-69c4-56db-9285-5b525ac941d9
-- title:
--   Symmetrization: unit Second apply formula
-- statement:
--   The Symmetrization construction uses the unit Second apply formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L647-L651
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L647-L651

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable (k : Type*) {R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}
variable [DecidableEq R] [DecidableEq P]

theorem Formalism.CohomologicalDescent.Symmetrization.unitSecond_apply_formula (j : Fin n) (a b : R) (z : Tens R P M n) (g : Fin n → R × P) :
    unitY k j a b z g = if (g j).1 = a then z (Function.update g j (b, (g j).2)) else 0 := by sorry
