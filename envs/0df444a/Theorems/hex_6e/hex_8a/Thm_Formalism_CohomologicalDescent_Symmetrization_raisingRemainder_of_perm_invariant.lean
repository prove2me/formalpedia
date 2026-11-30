-- Prove2me | Theorems.hex_6e.hex_8a.Thm_Formalism_CohomologicalDescent_Symmetrization_raisingRemainder_of_perm_invariant
-- name    : Formalism.CohomologicalDescent.Symmetrization.raisingRemainder_of_perm_invariant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:32:14.171348+00:00
-- url     : https://prove2.me/theorems/6e8a3257-7e7d-5cf9-8c6c-7a19ba626808
-- title:
--   Symmetrization: raising Remainder of perm invariant
-- statement:
--   The Symmetrization construction uses the raising Remainder of perm invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1125-L1161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1125-L1161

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

theorem Formalism.CohomologicalDescent.Symmetrization.raisingRemainder_of_perm_invariant (n : ℕ) (v : R × P) (z : Tens R P S.W (n + 1)) (hz : ∀ σ, perm k σ z = z) :
    raisingRemainder S n v z = (n + 1) • contr k (Fin.last n) v (S.w • z - xJM k S.EW (Fin.last n) z) := by sorry
