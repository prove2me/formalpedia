-- Prove2me | Theorems.hex_c4.hex_e0.Thm_Formalism_CohomologicalDescent_Symmetrization_unitOnTensor_apply
-- name    : Formalism.CohomologicalDescent.Symmetrization.unitOnTensor_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:54:01.414118+00:00
-- url     : https://prove2.me/theorems/c4e0a19d-6518-4b08-9e81-e1d2d475aa8a
-- title:
--   Symmetrization: unit On Tensor apply
-- statement:
--   The Symmetrization construction uses the unit On Tensor apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L305-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L305-L309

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

theorem Formalism.CohomologicalDescent.Symmetrization.unitOnTensor_apply (j : Fin n) (a b : R) (z : Tens R P M n) (g : Fin n → R × P) :
    unitY k j a b z g = if (g j).1 = a then z (Function.update g j (b, (g j).2)) else 0 := by sorry
