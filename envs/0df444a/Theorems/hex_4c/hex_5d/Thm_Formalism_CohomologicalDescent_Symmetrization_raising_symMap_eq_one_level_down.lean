-- Prove2me | Theorems.hex_4c.hex_5d.Thm_Formalism_CohomologicalDescent_Symmetrization_raising_symMap_eq_one_level_down
-- name    : Formalism.CohomologicalDescent.Symmetrization.raising_symMap_eq_one_level_down
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:33:12.406185+00:00
-- url     : https://prove2.me/theorems/4c5d04cf-62f7-414d-870a-45642945670e
-- title:
--   Symmetrization: raising sym Map eq one level down
-- statement:
--   The Symmetrization construction uses the raising sym Map eq one level down property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1088-L1109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1088-L1109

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

theorem Formalism.CohomologicalDescent.Symmetrization.raising_symMap_eq_one_level_down : ∀ (n : ℕ) (v0 : R × P) (z : Tens R P S.W (n + 1)),
    S.e v0 (S.mu (n + 1) z) = S.mu n (raisingRemainder S n v0 z) := by sorry
