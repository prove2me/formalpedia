-- Prove2me | Theorems.hex_ab.hex_42.Thm_Formalism_CohomologicalDescent_Symmetrization_card_perms_matching_content_eq_mfact
-- name    : Formalism.CohomologicalDescent.Symmetrization.card_perms_matching_content_eq_mfact
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:33:57.176682+00:00
-- url     : https://prove2.me/theorems/ab425411-d14d-5df2-9541-cf1fe87a7950
-- title:
--   Symmetrization: card perms matching content eq mfact
-- statement:
--   The Symmetrization construction uses the card perms matching content eq mfact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1419-L1439
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1419-L1439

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
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {ι : Type*} {n : ℕ}
variable [DecidableEq ι]
variable [Fintype ι]

theorem Formalism.CohomologicalDescent.Symmetrization.card_perms_matching_content_eq_mfact (g g' : Fin n → ι) (h : cont g = cont g') :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => g ∘ σ = g').card = mfact (cont g) := by sorry
