-- Prove2me | Theorems.hex_5d.hex_21.Thm_Formalism_CohomologicalDescent_Symmetrization_onModule_apply_eval
-- name    : Formalism.CohomologicalDescent.Symmetrization.onModule_apply_eval
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:57:21.530159+00:00
-- url     : https://prove2.me/theorems/5d2137fd-c557-42af-8fdf-13ff1c3f2869
-- title:
--   Symmetrization: on Module apply eval
-- statement:
--   The Symmetrization construction uses the on Module apply eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L642-L643
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L642-L643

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

theorem Formalism.CohomologicalDescent.Symmetrization.onModule_apply_eval (T : Module.End k M) (z : Tens R P M n) (g : Fin n → R × P) :
    onM k T z g = T (z g) := by sorry
