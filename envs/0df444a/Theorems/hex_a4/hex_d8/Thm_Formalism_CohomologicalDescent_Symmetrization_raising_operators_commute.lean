-- Prove2me | Theorems.hex_a4.hex_d8.Thm_Formalism_CohomologicalDescent_Symmetrization_raising_operators_commute
-- name    : Formalism.CohomologicalDescent.Symmetrization.raising_operators_commute
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:32:25.070376+00:00
-- url     : https://prove2.me/theorems/a4d856d9-0519-5254-b96e-6e89bdcf8b9c
-- title:
--   Symmetrization: raising operators commute
-- statement:
--   The Symmetrization construction uses the raising operators commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L752-L755
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L752-L755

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

theorem Formalism.CohomologicalDescent.Symmetrization.raising_operators_commute (u v : R × P) : S.e u * S.e v = S.e v * S.e u := by sorry
