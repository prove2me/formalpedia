-- Prove2me | Theorems.hex_6d.hex_df.Thm_Formalism_CohomologicalDescent_Symmetrization_update_first_snd_eq
-- name    : Formalism.CohomologicalDescent.Symmetrization.update_first_snd_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:32:06.973085+00:00
-- url     : https://prove2.me/theorems/6ddf496a-b16f-5038-9435-26b11cd67214
-- title:
--   Symmetrization: update first snd eq
-- statement:
--   The Symmetrization construction uses the update first snd eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L297-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L297-L301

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

theorem Formalism.CohomologicalDescent.Symmetrization.update_first_snd_eq [DecidableEq (Fin n)] (g : Fin n → R × P) (i : Fin n) (b : R) (s : Fin n) :
    (Function.update g i (b, (g i).2) s).2 = (g s).2 := by sorry
