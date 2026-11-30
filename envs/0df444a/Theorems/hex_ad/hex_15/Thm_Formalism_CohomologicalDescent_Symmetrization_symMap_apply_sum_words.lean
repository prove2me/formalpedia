-- Prove2me | Theorems.hex_ad.hex_15.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_apply_sum_words
-- name    : Formalism.CohomologicalDescent.Symmetrization.symMap_apply_sum_words
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:57:12.507722+00:00
-- url     : https://prove2.me/theorems/ad152f00-bccd-4f5d-96e4-adaf1a0f5315
-- title:
--   Symmetrization: sym Map apply sum words
-- statement:
--   The Symmetrization construction uses the sym Map apply sum words property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L834-L835
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L834-L835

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
  (S : HidaSetting k V P R)
variable [Fintype P] [Fintype R]

theorem Formalism.CohomologicalDescent.Symmetrization.symMap_apply_sum_words (n : ℕ) (z : Tens R P S.W n) : S.mu n z = ∑ g, S.Fw g (z g : V) := by sorry
