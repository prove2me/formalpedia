-- Prove2me | Theorems.hex_b2.hex_27.Thm_Formalism_CohomologicalDescent_Symmetrization_mixedCasimir_apply
-- name    : Formalism.CohomologicalDescent.Symmetrization.mixedCasimir_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:37:19.356203+00:00
-- url     : https://prove2.me/theorems/b2272c00-9891-443a-970d-4a63ef92faea
-- title:
--   Symmetrization: mixed Casimir apply
-- statement:
--   The Symmetrization construction uses the mixed Casimir apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1207-L1214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1207-L1214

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

theorem Formalism.CohomologicalDescent.Symmetrization.mixedCasimir_apply (EM : R → R → Module.End k M) (j : Fin n) (z : Tens R P M n) (g) :
    Om k EM j z g = ∑ b', EM b' (g j).1 (z (Function.update g j (b', (g j).2))) := by sorry
