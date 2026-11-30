-- Prove2me | Theorems.hex_72.hex_4e.Thm_Formalism_CohomologicalDescent_Symmetrization_unitSecond_mul_unitSecond
-- name    : Formalism.CohomologicalDescent.Symmetrization.unitSecond_mul_unitSecond
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:32:03.696289+00:00
-- url     : https://prove2.me/theorems/724e7383-6bb8-511c-b2a7-0943b7f12dec
-- title:
--   Symmetrization: unit Second mul unit Second
-- statement:
--   The Symmetrization construction uses the unit Second mul unit Second property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L311-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L311-L317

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

theorem Formalism.CohomologicalDescent.Symmetrization.unitSecond_mul_unitSecond (j : Fin n) (a b c d : R) :
    (unitY k j a b * unitY k j c d : Module.End k (Tens R P M n)) = if b = c then unitY k j a d else 0 := by sorry
