-- Prove2me | Theorems.hex_55.hex_04.Thm_Formalism_CohomologicalDescent_Symmetrization_apply_insertNth_eq_of_perm_invariant
-- name    : Formalism.CohomologicalDescent.Symmetrization.apply_insertNth_eq_of_perm_invariant
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:33:56.167292+00:00
-- url     : https://prove2.me/theorems/550406b4-0330-5ade-ae46-72775b6d1299
-- title:
--   Symmetrization: apply insert Nth eq of perm invariant
-- statement:
--   The Symmetrization construction uses the apply insert Nth eq of perm invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L687-L697
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L687-L697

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

theorem Formalism.CohomologicalDescent.Symmetrization.apply_insertNth_eq_of_perm_invariant (z : Tens R P M (n + 1)) (hz : ∀ σ, perm k σ z = z) (j j' : Fin (n + 1))
    (x : R × P) (g : Fin n → R × P) : z (j.insertNth x g) = z (j'.insertNth x g) := by sorry
