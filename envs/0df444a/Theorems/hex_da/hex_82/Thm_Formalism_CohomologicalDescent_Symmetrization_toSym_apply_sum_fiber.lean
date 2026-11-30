-- Prove2me | Theorems.hex_da.hex_82.Thm_Formalism_CohomologicalDescent_Symmetrization_toSym_apply_sum_fiber
-- name    : Formalism.CohomologicalDescent.Symmetrization.toSym_apply_sum_fiber
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:57:20.736324+00:00
-- url     : https://prove2.me/theorems/da82806c-a3a6-46ba-b08b-e7f2a374365c
-- title:
--   Symmetrization: to Sym apply sum fiber
-- statement:
--   The Symmetrization construction uses the to Sym apply sum fiber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1447-L1450
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1447-L1450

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

theorem Formalism.CohomologicalDescent.Symmetrization.toSym_apply_sum_fiber (z : Tens R P M n) (m : Sym (R × P) n) :
    toSym k z m = ∑ g ∈ Finset.univ.filter (fun g : Fin n → R × P => cont g = m), z g := by sorry
