-- Prove2me | Theorems.hex_6a.hex_3d.Thm_Formalism_CohomologicalDescent_Symmetrization_eval_jucysMurphyPoly_eq_product
-- name    : Formalism.CohomologicalDescent.Symmetrization.eval_jucysMurphyPoly_eq_product
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:32:29.214769+00:00
-- url     : https://prove2.me/theorems/6a3d4703-956f-51f6-b458-7d2f1c3d9f24
-- title:
--   Symmetrization: eval jucys Murphy Poly eq product
-- statement:
--   The Symmetrization construction uses the eval jucys Murphy Poly eq product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L552-L558
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L552-L558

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable (k : Type*) {R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}
variable [DecidableEq R] [DecidableEq P]
variable [Fintype R]

theorem Formalism.CohomologicalDescent.Symmetrization.eval_jucysMurphyPoly_eq_product (EM : R → R → Module.End k M) (t : k) :
    evalAtCentral k t (AApoly k EM n) = (AA k EM n t : Module.End k (Tens R P M n)) := by sorry
