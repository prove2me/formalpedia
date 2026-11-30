-- Prove2me | Theorems.hex_92.hex_c3.Thm_Formalism_CohomologicalDescent_Symmetrization_mixedCasimir_apply_sum
-- name    : Formalism.CohomologicalDescent.Symmetrization.mixedCasimir_apply_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:01:37.819931+00:00
-- url     : https://prove2.me/theorems/92c356fd-0bea-4986-a3e5-10de70c64e12
-- title:
--   Symmetrization: mixed Casimir apply sum
-- statement:
--   The Symmetrization construction uses the mixed Casimir apply sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L659-L668
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L659-L668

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

theorem Formalism.CohomologicalDescent.Symmetrization.mixedCasimir_apply_sum [Fintype R] (EM : R → R → Module.End k M) (j : Fin n) (z : Tens R P M n)
    (g : Fin n → R × P) :
    Om k EM j z g = ∑ b', EM b' (g j).1 (z (Function.update g j (b', (g j).2))) := by sorry
