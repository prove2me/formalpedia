-- Prove2me | Theorems.hex_93.hex_db.Thm_Formalism_CohomologicalDescent_Symmetrization_onModule_commute_unitSecond
-- name    : Formalism.CohomologicalDescent.Symmetrization.onModule_commute_unitSecond
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:11:59.912948+00:00
-- url     : https://prove2.me/theorems/93db6f01-93db-5c86-98bc-3d15af2a8b18
-- title:
--   Symmetrization: on Module commute unit Second
-- statement:
--   The Symmetrization construction uses the on Module commute unit Second property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L326-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L326-L330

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
variable [DecidableEq R] [DecidableEq P]

theorem Formalism.CohomologicalDescent.Symmetrization.onModule_commute_unitSecond (T : Module.End k M) (j : Fin n) (a b : R) :
    Commute (onM k T : Module.End k (Tens R P M n)) (unitY k j a b) := by sorry
