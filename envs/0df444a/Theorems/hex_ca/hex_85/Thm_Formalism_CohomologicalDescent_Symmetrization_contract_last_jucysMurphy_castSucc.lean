-- Prove2me | Theorems.hex_ca.hex_85.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_last_jucysMurphy_castSucc
-- name    : Formalism.CohomologicalDescent.Symmetrization.contract_last_jucysMurphy_castSucc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:34:03.902698+00:00
-- url     : https://prove2.me/theorems/ca85b771-359c-5d98-8f9c-cec9b39dad90
-- title:
--   Symmetrization: contract last jucys Murphy cast Succ
-- statement:
--   The Symmetrization construction uses the contract last jucys Murphy cast Succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1231-L1250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1231-L1250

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
variable {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}
variable [DecidableEq R] [DecidableEq P]
variable [Fintype R]

theorem Formalism.CohomologicalDescent.Symmetrization.contract_last_jucysMurphy_castSucc (EM : R → R → Module.End k M) (j : Fin n) (v : R × P) (z : Tens R P M (n + 1)) :
    contr k (Fin.last n) v (xJM k EM j.castSucc z) = xJM k EM j (contr k (Fin.last n) v z) := by sorry
