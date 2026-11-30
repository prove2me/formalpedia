-- Prove2me | Theorems.hex_7a.hex_b0.Thm_GlobalTheory_finsupp_exists_form_of_span
-- name    : GlobalTheory.finsupp_exists_form_of_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:40:01.067125+00:00
-- url     : https://prove2.me/theorems/7ab03348-43be-5e25-b1cf-5bddcf43f8d2
-- title:
--   Global Theory: finsupp exists form of span
-- statement:
--   The Global Theory construction uses the finsupp exists form of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/ExistsMemTranslateUnimodularPairOfStableRangeLe.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/ExistsMemTranslateUnimodularPairOfStableRangeLe.lean#L18-L26

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_07.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_StabDirectedSystem
import Definitions.hex_89.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsMemTranslateUnimodularPairOfStableRangeLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix UpperTheory.V.KL
open GlobalTheory

theorem GlobalTheory.finsupp_exists_form_of_span {R : Type} [CommRing R] (u : ℕ →₀ R)
    (h : Ideal.span (Set.range fun i => u i) = ⊤) : ∃ g : (ℕ →₀ R) →ₗ[R] R, g u = 1 := by sorry
