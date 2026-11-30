-- Prove2me | Theorems.hex_c9.hex_f6.Thm_Formalism_CohomologicalDescent_Symmetrization_permSecond_mul_jucysMurphy
-- name    : Formalism.CohomologicalDescent.Symmetrization.permSecond_mul_jucysMurphy
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:32:24.155174+00:00
-- url     : https://prove2.me/theorems/c9f600c3-3110-5e31-9dc4-3a148efdd050
-- title:
--   Symmetrization: perm Second mul jucys Murphy
-- statement:
--   The Symmetrization construction uses the perm Second mul jucys Murphy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L493-L498
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L493-L498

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
variable [Fintype R]

theorem Formalism.CohomologicalDescent.Symmetrization.permSecond_mul_jucysMurphy (EM : R → R → Module.End k M) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    (permY k σ * xJM k EM j : Module.End k (Tens R P M n)) =
      (Om k EM (σ j) + ∑ j' ∈ Finset.univ.filter (· < j), permY k (Equiv.swap (σ j') (σ j))) * permY k σ := by sorry
