-- Prove2me | Theorems.hex_9a.hex_07.Thm_Formalism_CohomologicalDescent_Symmetrization_perm_sum_over_perms_eq
-- name    : Formalism.CohomologicalDescent.Symmetrization.perm_sum_over_perms_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:32:24.237982+00:00
-- url     : https://prove2.me/theorems/9a076c28-4e30-5167-837b-f93210c868dc
-- title:
--   Symmetrization: perm sum over perms eq
-- statement:
--   The Symmetrization construction uses the perm sum over perms eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1312-L1318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1312-L1318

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

theorem Formalism.CohomologicalDescent.Symmetrization.perm_sum_over_perms_eq {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}
    (z : Tens R P M n) (τ : Equiv.Perm (Fin n)) :
    perm k τ (∑ σ : Equiv.Perm (Fin n), perm k σ z) = ∑ σ : Equiv.Perm (Fin n), perm k σ z := by sorry
