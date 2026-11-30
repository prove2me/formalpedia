-- Prove2me | Theorems.hex_c9.hex_d1.Thm_Formalism_CohomologicalDescent_Symmetrization_commute_list_prod_of_commute_adjacent
-- name    : Formalism.CohomologicalDescent.Symmetrization.commute_list_prod_of_commute_adjacent
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:34:00.382043+00:00
-- url     : https://prove2.me/theorems/c9d1f968-0a4c-5a44-98dd-28abc6fb94a2
-- title:
--   Symmetrization: commute list prod of commute adjacent
-- statement:
--   The Symmetrization construction uses the commute list prod of commute adjacent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L8-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L8-L31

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization

theorem Formalism.CohomologicalDescent.Symmetrization.commute_list_prod_of_commute_adjacent {B : Type*} [Ring B] (c : B) : ∀ (n : ℕ) (y : Fin n → B) (j : ℕ) (hj : j + 1 < n),
    Commute c (y ⟨j, by omega⟩ * y ⟨j + 1, hj⟩) →
    (∀ l : Fin n, l.val ≠ j → l.val ≠ j + 1 → Commute c (y l)) →
    Commute c (List.ofFn y).prod := by sorry
