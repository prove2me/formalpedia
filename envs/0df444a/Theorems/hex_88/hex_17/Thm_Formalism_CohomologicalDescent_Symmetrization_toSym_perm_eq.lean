-- Prove2me | Theorems.hex_88.hex_17.Thm_Formalism_CohomologicalDescent_Symmetrization_toSym_perm_eq
-- name    : Formalism.CohomologicalDescent.Symmetrization.toSym_perm_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:32:11.329504+00:00
-- url     : https://prove2.me/theorems/88173097-2665-5385-8614-76765b4b35a5
-- title:
--   Symmetrization: to Sym perm eq
-- statement:
--   The Symmetrization construction uses the to Sym perm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1474-L1492
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1474-L1492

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] [DecidableEq R] [DecidableEq P] [Fintype R]
  [Fintype P] {n : ℕ}

theorem Formalism.CohomologicalDescent.Symmetrization.toSym_perm_eq (z : Tens R P M n) (σ : Equiv.Perm (Fin n)) : toSym k (perm k σ z) = toSym k z := by sorry
