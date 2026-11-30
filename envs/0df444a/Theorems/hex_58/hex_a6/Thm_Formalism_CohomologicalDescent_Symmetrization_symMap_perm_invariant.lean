-- Prove2me | Theorems.hex_58.hex_a6.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_perm_invariant
-- name    : Formalism.CohomologicalDescent.Symmetrization.symMap_perm_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:32:17.901486+00:00
-- url     : https://prove2.me/theorems/58a690d0-ba49-5b8c-9e11-3b4b4939b289
-- title:
--   Symmetrization: sym Map perm invariant
-- statement:
--   The Symmetrization construction uses the sym Map perm invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L850-L859
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L850-L859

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
variable [Fintype P] [Fintype R]

theorem Formalism.CohomologicalDescent.Symmetrization.symMap_perm_invariant (n : ℕ) (σ : Equiv.Perm (Fin n)) (z : Tens R P S.W n) :
    S.mu n (perm k σ z) = S.mu n z := by sorry
