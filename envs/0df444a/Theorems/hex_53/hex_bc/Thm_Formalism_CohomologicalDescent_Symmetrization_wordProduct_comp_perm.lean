-- Prove2me | Theorems.hex_53.hex_bc.Thm_Formalism_CohomologicalDescent_Symmetrization_wordProduct_comp_perm
-- name    : Formalism.CohomologicalDescent.Symmetrization.wordProduct_comp_perm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:32:11.781026+00:00
-- url     : https://prove2.me/theorems/53bcb2b3-60c4-5da4-949d-6ef94be3d916
-- title:
--   Symmetrization: word Product comp perm
-- statement:
--   The Symmetrization construction uses the word Product comp perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L829-L830
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L829-L830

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

theorem Formalism.CohomologicalDescent.Symmetrization.wordProduct_comp_perm {n : ℕ} (g : Fin n → R × P) (σ : Equiv.Perm (Fin n)) : S.Fw (g ∘ σ) = S.Fw g := by sorry
