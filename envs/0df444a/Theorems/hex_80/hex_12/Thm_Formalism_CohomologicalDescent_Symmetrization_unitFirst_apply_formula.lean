-- Prove2me | Theorems.hex_80.hex_12.Thm_Formalism_CohomologicalDescent_Symmetrization_unitFirst_apply_formula
-- name    : Formalism.CohomologicalDescent.Symmetrization.unitFirst_apply_formula
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:01:19.164292+00:00
-- url     : https://prove2.me/theorems/8012d915-b716-477d-bfc3-eff8d3cc39ff
-- title:
--   Symmetrization: unit First apply formula
-- statement:
--   The Symmetrization construction uses the unit First apply formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L653-L657
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L653-L657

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

theorem Formalism.CohomologicalDescent.Symmetrization.unitFirst_apply_formula (j : Fin n) (a b : P) (z : Tens R P M n) (g : Fin n → R × P) :
    unitX k j a b z g = if (g j).2 = a then z (Function.update g j ((g j).1, b)) else 0 := by sorry
