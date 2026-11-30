-- Prove2me | Theorems.hex_89.hex_99.Thm_Formalism_CohomologicalDescent_Symmetrization_weightOfMultiset_eq_sum_roots
-- name    : Formalism.CohomologicalDescent.Symmetrization.weightOfMultiset_eq_sum_roots
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:11:53.337784+00:00
-- url     : https://prove2.me/theorems/8999d244-a371-5506-979c-4d47d43df9ea
-- title:
--   Symmetrization: weight Of Multiset eq sum roots
-- statement:
--   The Symmetrization construction uses the weight Of Multiset eq sum roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1785-L1788
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1785-L1788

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
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {R P : Type*} [DecidableEq R] [DecidableEq P]

theorem Formalism.CohomologicalDescent.Symmetrization.weightOfMultiset_eq_sum_roots (s : Multiset (R × P)) : weightOfMultiset s = (s.map letterRoot).sum := by sorry
