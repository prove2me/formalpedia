-- Prove2me | Theorems.hex_bd.hex_06.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_zero_diagFirst
-- name    : Formalism.CohomologicalDescent.Symmetrization.contract_zero_diagFirst
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:31:22.232378+00:00
-- url     : https://prove2.me/theorems/bd06b57f-2b81-5fd6-9546-fd5c40c8bf5f
-- title:
--   Symmetrization: contract zero diag First
-- statement:
--   The Symmetrization construction uses the contract zero diag First property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L881-L898
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L881-L898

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

theorem Formalism.CohomologicalDescent.Symmetrization.contract_zero_diagFirst (n : ℕ) (w : k) (α β : P) (v : R × P) (z : Tens R P S.W (n + 1)) :
    contr k 0 v (diagX k w α β z) =
      diagX k w α β (contr k 0 v z) - (if v.2 = β then contr k 0 (v.1, α) z else 0) := by sorry
