-- Prove2me | Theorems.hex_7f.hex_b9.Thm_Formalism_MainNotions_G_GLWeightTheory_exponent_factorial_ne_zero
-- name    : Formalism.MainNotions.G.GLWeightTheory.exponent_factorial_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:38:47.463994+00:00
-- url     : https://prove2.me/theorems/7fb91b53-d338-5038-a0ae-a31e327f6bff
-- title:
--   GLWeight Theory: exponent factorial ne zero
-- statement:
--   The GLWeight Theory construction uses the exponent factorial ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DividedPowerPadicValuationBound.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DividedPowerPadicValuationBound.lean#L64-L66

import Definitions.hex_2c.hex_01.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralPolyLinearMapClosed
import Definitions.hex_13.hex_1d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DividedPowerPadicValuationBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.exponent_factorial_ne_zero {σ : Type} (m : σ →₀ ℕ) : expFact m ≠ 0 := by sorry
