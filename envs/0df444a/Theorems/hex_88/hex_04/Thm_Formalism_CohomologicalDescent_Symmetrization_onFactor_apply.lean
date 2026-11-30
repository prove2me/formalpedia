-- Prove2me | Theorems.hex_88.hex_04.Thm_Formalism_CohomologicalDescent_Symmetrization_onFactor_apply
-- name    : Formalism.CohomologicalDescent.Symmetrization.onFactor_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:34:05.274245+00:00
-- url     : https://prove2.me/theorems/88041324-0a87-510b-b73e-3743ac22c7a4
-- title:
--   Symmetrization: on Factor apply
-- statement:
--   The Symmetrization construction uses the on Factor apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1195-L1195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1195-L1195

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}

theorem Formalism.CohomologicalDescent.Symmetrization.onFactor_apply (T : Module.End k M) (z : Tens R P M n) (g) : onM k T z g = T (z g) := by sorry
