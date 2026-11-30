-- Prove2me | Theorems.hex_a2.hex_be.Thm_Formalism_CohomologicalDescent_Symmetrization_transposition_commute_disjoint_pair
-- name    : Formalism.CohomologicalDescent.Symmetrization.transposition_commute_disjoint_pair
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:32:04.134028+00:00
-- url     : https://prove2.me/theorems/a2bef58e-dbec-5136-a256-234fe36e04fb
-- title:
--   Symmetrization: transposition commute disjoint pair
-- statement:
--   The Symmetrization construction uses the transposition commute disjoint pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L121-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L121-L125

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
variable {A R : Type*} [Ring A] [Fintype R] [DecidableEq R]
variable (ε : ℕ → R → R → A) (H1 : ∀ j, GlRel (ε j))
  (H2 : ∀ i j, i ≠ j → ∀ a b c d, Commute (ε i a b) (ε j c d))
include H2

theorem Formalism.CohomologicalDescent.Symmetrization.transposition_commute_disjoint_pair (i j l m : ℕ) (hli : l ≠ i) (hlj : l ≠ j) (hmi : m ≠ i) (hmj : m ≠ j) :
    Commute (positionTransposition ε i j) (positionTransposition ε l m) := by sorry
