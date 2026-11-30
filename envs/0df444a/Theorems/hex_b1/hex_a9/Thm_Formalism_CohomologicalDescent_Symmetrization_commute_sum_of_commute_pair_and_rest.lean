-- Prove2me | Theorems.hex_b1.hex_a9.Thm_Formalism_CohomologicalDescent_Symmetrization_commute_sum_of_commute_pair_and_rest
-- name    : Formalism.CohomologicalDescent.Symmetrization.commute_sum_of_commute_pair_and_rest
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:33:20.329052+00:00
-- url     : https://prove2.me/theorems/b1a9578d-d537-4f0b-81c3-8cdacb4e296b
-- title:
--   Symmetrization: commute sum of commute pair and rest
-- statement:
--   The Symmetrization construction uses the commute sum of commute pair and rest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L141-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L141-L149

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
omit [Fintype R] [DecidableEq R]

theorem Formalism.CohomologicalDescent.Symmetrization.commute_sum_of_commute_pair_and_rest (c : A) (f : ℕ → A) (s : Finset ℕ) (a i : ℕ) (ha : a ∈ s) (hi : i ∈ s) (hai : a ≠ i)
    (h1 : Commute c (f a + f i)) (h2 : ∀ b ∈ s, b ≠ a → b ≠ i → Commute c (f b)) :
    Commute c (∑ b ∈ s, f b) := by sorry
