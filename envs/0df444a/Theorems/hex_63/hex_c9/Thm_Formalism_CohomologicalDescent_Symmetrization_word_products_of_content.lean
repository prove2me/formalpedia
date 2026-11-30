-- Prove2me | Theorems.hex_63.hex_c9.Thm_Formalism_CohomologicalDescent_Symmetrization_word_products_of_content
-- name    : Formalism.CohomologicalDescent.Symmetrization.word_products_of_content
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:59:22.563611+00:00
-- url     : https://prove2.me/theorems/63c9bebe-636a-4b95-bb5a-6e4de9be77b0
-- title:
--   Symmetrization: word products of content
-- statement:
--   The Symmetrization construction uses the word products of content property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L820-L827
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L820-L827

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

theorem Formalism.CohomologicalDescent.Symmetrization.word_products_of_content {n : ℕ} (g : Fin n → R × P) : S.Fs (cont g) = S.Fw g ∧ S.Es (cont g) = S.Ew g := by sorry
