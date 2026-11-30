-- Prove2me | Theorems.hex_a1.hex_28.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_zero_permSecond_swap_succ
-- name    : Formalism.CohomologicalDescent.Symmetrization.contract_zero_permSecond_swap_succ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:34:38.004614+00:00
-- url     : https://prove2.me/theorems/a128c952-e84c-4f9c-b700-bf92589928a5
-- title:
--   Symmetrization: contract zero perm Second swap succ
-- statement:
--   The Symmetrization construction uses the contract zero perm Second swap succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1070-L1080
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1070-L1080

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

theorem Formalism.CohomologicalDescent.Symmetrization.contract_zero_permSecond_swap_succ (m : ℕ) (j l : Fin m) (v : R × P) (z : Tens R P S.W (m + 1)) :
    contr k 0 v (permY k (Equiv.swap j.succ l.succ) z) = permY k (Equiv.swap j l) (contr k 0 v z) := by sorry
