-- Prove2me | Theorems.hex_5e.hex_09.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_firstPositionRemainder_eq
-- name    : Formalism.CohomologicalDescent.Symmetrization.symMap_firstPositionRemainder_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:32:25.260375+00:00
-- url     : https://prove2.me/theorems/5e092832-7b37-41dd-846d-3d6d1ced71ae
-- title:
--   Symmetrization: sym Map first Position Remainder eq
-- statement:
--   The Symmetrization construction uses the sym Map first Position Remainder eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1046-L1057
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1046-L1057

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

theorem Formalism.CohomologicalDescent.Symmetrization.symMap_firstPositionRemainder_eq (n : ℕ) (v0 : R × P) (z : Tens R P S.W (n + 1)) :
    S.mu n (firstPositionRemainder S n v0 z) = S.mu n (leviRemainder S n v0 z) := by sorry
