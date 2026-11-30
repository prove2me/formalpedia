-- Prove2me | Theorems.hex_68.hex_7b.Thm_UpperTheory_Esk_RadialIntegralLemmas_radial_integral_unit_circle_eq
-- name    : UpperTheory.Esk.RadialIntegralLemmas.radial_integral_unit_circle_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:06:21.358953+00:00
-- url     : https://prove2.me/theorems/687b24b6-af86-45a5-b110-0f048f6f7328
-- title:
--   Radial Integral Lemmas: radial integral unit circle eq
-- statement:
--   The Radial Integral Lemmas construction uses the radial integral unit circle eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/RadialIntegralUnitCircleEq.lean#L21-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/RadialIntegralUnitCircleEq.lean#L21-L56

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_6f.hex_85.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_RadialIntegralUnitCircleEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.RadialIntegralLemmas
open UpperTheory.Esk

theorem UpperTheory.Esk.RadialIntegralLemmas.radial_integral_unit_circle_eq (n : ℕ) (K ζ : ℂ) (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) :
    ∫ r in (0 : ℝ)..1, K * (4 * (r : ℂ) * (1 - (r : ℂ) ^ 2) ^ n / (1 - ζ * (r : ℂ) ^ 2) ^ (n + 2))
      = K * (2 / (((n : ℂ) + 1) * (1 - ζ))) := by sorry
