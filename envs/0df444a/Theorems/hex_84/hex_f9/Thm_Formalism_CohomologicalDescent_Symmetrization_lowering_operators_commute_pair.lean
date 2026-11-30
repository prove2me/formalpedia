-- Prove2me | Theorems.hex_84.hex_f9.Thm_Formalism_CohomologicalDescent_Symmetrization_lowering_operators_commute_pair
-- name    : Formalism.CohomologicalDescent.Symmetrization.lowering_operators_commute_pair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:32:16.318189+00:00
-- url     : https://prove2.me/theorems/84f9a098-0b12-51ae-a5f7-781cdf17f3dc
-- title:
--   Symmetrization: lowering operators commute pair
-- statement:
--   The Symmetrization construction uses the lowering operators commute pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L747-L750
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L747-L750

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  (S : HidaSetting k V P R)

theorem Formalism.CohomologicalDescent.Symmetrization.lowering_operators_commute_pair (u v : R × P) : S.f u * S.f v = S.f v * S.f u := by sorry
