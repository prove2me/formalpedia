-- Prove2me | Theorems.hex_9c.hex_b7.Thm_Formalism_MainNotions_G_GLWeightTheory_exponent_factorial_ne_zero_of
-- name    : Formalism.MainNotions.G.GLWeightTheory.exponent_factorial_ne_zero_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:19:26.348657+00:00
-- url     : https://prove2.me/theorems/9cb7141c-aa39-5561-b689-1265363243dd
-- title:
--   GLWeight Theory: exponent factorial ne zero of
-- statement:
--   The GLWeight Theory construction uses the exponent factorial ne zero of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PolarizationDividedPowerMonomial.lean#L111-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PolarizationDividedPowerMonomial.lean#L111-L113

import Definitions.hex_c8.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DividedPowersPreserveZero
import Definitions.hex_4a.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolarizationDividedPowerMonomial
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
variable {σ : Type}

theorem Formalism.MainNotions.G.GLWeightTheory.exponent_factorial_ne_zero_of (m : σ →₀ ℕ) : expFact m ≠ 0 := by sorry
