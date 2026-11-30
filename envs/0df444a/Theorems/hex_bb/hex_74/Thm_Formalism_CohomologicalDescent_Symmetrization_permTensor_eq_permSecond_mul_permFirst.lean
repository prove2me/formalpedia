-- Prove2me | Theorems.hex_bb.hex_74.Thm_Formalism_CohomologicalDescent_Symmetrization_permTensor_eq_permSecond_mul_permFirst
-- name    : Formalism.CohomologicalDescent.Symmetrization.permTensor_eq_permSecond_mul_permFirst
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:32:05.527055+00:00
-- url     : https://prove2.me/theorems/bb7450a6-c01c-5d31-8106-563412419683
-- title:
--   Symmetrization: perm Tensor eq perm Second mul perm First
-- statement:
--   The Symmetrization construction uses the perm Tensor eq perm Second mul perm First property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L285-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L285-L287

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

theorem Formalism.CohomologicalDescent.Symmetrization.permTensor_eq_permSecond_mul_permFirst (σ : Equiv.Perm (Fin n)) :
    (perm k σ : Module.End k (Tens R P M n)) = permY k σ * permX k σ := by sorry
