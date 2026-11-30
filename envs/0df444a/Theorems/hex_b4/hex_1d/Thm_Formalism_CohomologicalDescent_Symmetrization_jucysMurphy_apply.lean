-- Prove2me | Theorems.hex_b4.hex_1d.Thm_Formalism_CohomologicalDescent_Symmetrization_jucysMurphy_apply
-- name    : Formalism.CohomologicalDescent.Symmetrization.jucysMurphy_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T05:57:38.047761+00:00
-- url     : https://prove2.me/theorems/b41d40f4-e0b5-4524-91f1-f8388d2d6e3b
-- title:
--   Symmetrization: jucys Murphy apply
-- statement:
--   The Symmetrization construction uses the jucys Murphy apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1216-L1221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1216-L1221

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

theorem Formalism.CohomologicalDescent.Symmetrization.jucysMurphy_apply (EM : R → R → Module.End k M) (j : Fin n) (z : Tens R P M n) (g) :
    xJM k EM j z g = ∑ b', EM b' (g j).1 (z (Function.update g j (b', (g j).2))) +
      ∑ j' ∈ Finset.univ.filter (· < j), z (fun s => ((g (Equiv.swap j' j s)).1, (g s).2)) := by sorry
