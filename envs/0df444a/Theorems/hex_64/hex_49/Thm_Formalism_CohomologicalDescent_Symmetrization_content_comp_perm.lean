-- Prove2me | Theorems.hex_64.hex_49.Thm_Formalism_CohomologicalDescent_Symmetrization_content_comp_perm
-- name    : Formalism.CohomologicalDescent.Symmetrization.content_comp_perm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:34:00.64705+00:00
-- url     : https://prove2.me/theorems/6449c4cd-e0f5-5b2e-a258-6a714889de58
-- title:
--   Symmetrization: content comp perm
-- statement:
--   The Symmetrization construction uses the content comp perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L736-L740
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L736-L740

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

theorem Formalism.CohomologicalDescent.Symmetrization.content_comp_perm {ι : Type*} {n : ℕ} (g : Fin n → ι) (σ : Equiv.Perm (Fin n)) :
    cont (g ∘ σ) = cont g := by sorry
