-- Prove2me | Theorems.hex_7b.hex_49.Thm_Formalism_CohomologicalDescent_Symmetrization_jucysMurphyProduct_contract_last
-- name    : Formalism.CohomologicalDescent.Symmetrization.jucysMurphyProduct_contract_last
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:37:33.425079+00:00
-- url     : https://prove2.me/theorems/7b496a18-aa6e-5bdc-80ba-bc28f13212a0
-- title:
--   Symmetrization: jucys Murphy Product contract last
-- statement:
--   The Symmetrization construction uses the jucys Murphy Product contract last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1270-L1280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1270-L1280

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

theorem Formalism.CohomologicalDescent.Symmetrization.jucysMurphyProduct_contract_last (EM : R → R → Module.End k M) (t : k) (v : R × P) (z : Tens R P M (n + 1)) :
    AA k EM n t (contr k (Fin.last n) v (t • z - xJM k EM (Fin.last n) z)) =
      contr k (Fin.last n) v (AA k EM (n + 1) t z) := by sorry
