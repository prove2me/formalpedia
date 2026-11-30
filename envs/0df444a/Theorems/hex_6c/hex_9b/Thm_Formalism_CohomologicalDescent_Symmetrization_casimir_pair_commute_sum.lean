-- Prove2me | Theorems.hex_6c.hex_9b.Thm_Formalism_CohomologicalDescent_Symmetrization_casimir_pair_commute_sum
-- name    : Formalism.CohomologicalDescent.Symmetrization.casimir_pair_commute_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:33:58.630709+00:00
-- url     : https://prove2.me/theorems/6c9bf255-7c94-5f73-9a1d-6fe058b6f36d
-- title:
--   Symmetrization: casimir pair commute sum
-- statement:
--   The Symmetrization construction uses the casimir pair commute sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L73-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L73-L107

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

theorem Formalism.CohomologicalDescent.Symmetrization.casimir_pair_commute_sum (P Q : R → R → A) (hP : GlRel P) (hQ : GlRel Q) (hPQ : ∀ a b c d, Commute (P a b) (Q c d))
    (c d : R) : Commute (∑ b, ∑ b', P b b' * Q b' b) (P c d + Q c d) := by sorry
