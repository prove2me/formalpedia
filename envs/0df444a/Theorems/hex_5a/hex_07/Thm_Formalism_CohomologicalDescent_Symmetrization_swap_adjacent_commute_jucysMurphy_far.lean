-- Prove2me | Theorems.hex_5a.hex_07.Thm_Formalism_CohomologicalDescent_Symmetrization_swap_adjacent_commute_jucysMurphy_far
-- name    : Formalism.CohomologicalDescent.Symmetrization.swap_adjacent_commute_jucysMurphy_far
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:32:28.496207+00:00
-- url     : https://prove2.me/theorems/5a077f43-0dd7-5909-acf5-d38124adf87e
-- title:
--   Symmetrization: swap adjacent commute jucys Murphy far
-- statement:
--   The Symmetrization construction uses the swap adjacent commute jucys Murphy far property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L523-L538
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L523-L538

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

theorem Formalism.CohomologicalDescent.Symmetrization.swap_adjacent_commute_jucysMurphy_far (EM : R → R → Module.End k M) (j : Fin n) (hj : j.val + 1 < n) (l : Fin n)
    (h1 : l ≠ j) (h2 : l ≠ ⟨j.val + 1, hj⟩) :
    Commute (permY k (Equiv.swap j ⟨j.val + 1, hj⟩) : Module.End k (Tens R P M n)) (xJM k EM l) := by sorry
