-- Prove2me | Theorems.hex_5b.hex_0b.Thm_Formalism_CohomologicalDescent_Symmetrization_swap_mul_jucysMurphy_eq_sub_one
-- name    : Formalism.CohomologicalDescent.Symmetrization.swap_mul_jucysMurphy_eq_sub_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:32:29.089453+00:00
-- url     : https://prove2.me/theorems/5b0b8e22-8ed7-5a0f-8478-6ce8bada9ad0
-- title:
--   Symmetrization: swap mul jucys Murphy eq sub one
-- statement:
--   The Symmetrization construction uses the swap mul jucys Murphy eq sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L500-L521
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L500-L521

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

theorem Formalism.CohomologicalDescent.Symmetrization.swap_mul_jucysMurphy_eq_sub_one (EM : R → R → Module.End k M) (j : Fin n) (hj : j.val + 1 < n) :
    (permY k (Equiv.swap j ⟨j.val + 1, hj⟩) * xJM k EM j : Module.End k (Tens R P M n)) =
        xJM k EM ⟨j.val + 1, hj⟩ * permY k (Equiv.swap j ⟨j.val + 1, hj⟩) - 1 := by sorry
