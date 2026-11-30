-- Prove2me | Theorems.hex_bd.hex_09.Thm_Formalism_CohomologicalDescent_Symmetrization_raisingRemainder_eq_first_add_tail
-- name    : Formalism.CohomologicalDescent.Symmetrization.raisingRemainder_eq_first_add_tail
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:32:10.921273+00:00
-- url     : https://prove2.me/theorems/bd09f180-e842-5e3b-98b5-6b5d78ddbbe3
-- title:
--   Symmetrization: raising Remainder eq first add tail
-- statement:
--   The Symmetrization construction uses the raising Remainder eq first add tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L989-L992
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L989-L992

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
  [Fintype P] [Fintype R] (S : HidaSetting k V P R)

theorem Formalism.CohomologicalDescent.Symmetrization.raisingRemainder_eq_first_add_tail (n : ℕ) (v : R × P) (z : Tens R P S.W (n + 1)) :
    raisingRemainder S n v z = firstPositionRemainder S n v z + tailRemainder S n v z := by sorry
