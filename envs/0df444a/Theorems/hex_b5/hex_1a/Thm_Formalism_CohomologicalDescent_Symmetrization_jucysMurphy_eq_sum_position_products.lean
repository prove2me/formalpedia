-- Prove2me | Theorems.hex_b5.hex_1a.Thm_Formalism_CohomologicalDescent_Symmetrization_jucysMurphy_eq_sum_position_products
-- name    : Formalism.CohomologicalDescent.Symmetrization.jucysMurphy_eq_sum_position_products
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T05:57:50.570509+00:00
-- url     : https://prove2.me/theorems/b51a62fd-ea12-42ed-84dd-8bc73892baa0
-- title:
--   Symmetrization: jucys Murphy eq sum position products
-- statement:
--   The Symmetrization construction uses the jucys Murphy eq sum position products property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L433-L462
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L433-L462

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

theorem Formalism.CohomologicalDescent.Symmetrization.jucysMurphy_eq_sum_position_products (EM : R → R → Module.End k M) (j : Fin n) :
    (xJM k EM j : Module.End k (Tens R P M n)) =
      ∑ a ∈ Finset.range (j.val + 1), ∑ b, ∑ b', factorGenerator k EM n a b b' * factorGenerator k EM n (j.val + 1) b' b := by sorry
