-- Prove2me | Theorems.hex_4b.hex_75.Thm_Formalism_CohomologicalDescent_Symmetrization_permSecond_commute_onModule
-- name    : Formalism.CohomologicalDescent.Symmetrization.permSecond_commute_onModule
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:32:48.184189+00:00
-- url     : https://prove2.me/theorems/4b75d9af-55ca-4f3f-9c51-22b95f126c48
-- title:
--   Symmetrization: perm Second commute on Module
-- statement:
--   The Symmetrization construction uses the perm Second commute on Module property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L289-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L289-L291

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable (k : Type*) {R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}

theorem Formalism.CohomologicalDescent.Symmetrization.permSecond_commute_onModule (σ : Equiv.Perm (Fin n)) (T : Module.End k M) :
    Commute (permY k σ : Module.End k (Tens R P M n)) (onM k T) := by sorry
