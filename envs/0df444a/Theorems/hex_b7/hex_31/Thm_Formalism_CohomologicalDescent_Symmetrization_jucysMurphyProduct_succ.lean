-- Prove2me | Theorems.hex_b7.hex_31.Thm_Formalism_CohomologicalDescent_Symmetrization_jucysMurphyProduct_succ
-- name    : Formalism.CohomologicalDescent.Symmetrization.jucysMurphyProduct_succ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:37:18.443112+00:00
-- url     : https://prove2.me/theorems/b7313cbd-3346-524d-bcbd-f29eede49f75
-- title:
--   Symmetrization: jucys Murphy Product succ
-- statement:
--   The Symmetrization construction uses the jucys Murphy Product succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1263-L1268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1263-L1268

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

theorem Formalism.CohomologicalDescent.Symmetrization.jucysMurphyProduct_succ (EM : R → R → Module.End k M) (t : k) :
    (AA k EM (n + 1) t : Module.End k (Tens R P M (n + 1))) =
      (List.ofFn fun j : Fin n => t • (1 : Module.End k (Tens R P M (n + 1))) - xJM k EM j.castSucc).prod *
        (t • 1 - xJM k EM (Fin.last n)) := by sorry
