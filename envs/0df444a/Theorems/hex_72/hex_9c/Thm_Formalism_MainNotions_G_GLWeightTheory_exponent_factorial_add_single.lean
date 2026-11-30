-- Prove2me | Theorems.hex_72.hex_9c.Thm_Formalism_MainNotions_G_GLWeightTheory_exponent_factorial_add_single
-- name    : Formalism.MainNotions.G.GLWeightTheory.exponent_factorial_add_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:35:28.194123+00:00
-- url     : https://prove2.me/theorems/729c2ca7-6159-5de7-b572-ffee306737d9
-- title:
--   GLWeight Theory: exponent factorial add single
-- statement:
--   The GLWeight Theory construction uses the exponent factorial add single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PolarizationDividedPowerMonomial.lean#L97-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PolarizationDividedPowerMonomial.lean#L97-L109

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

theorem Formalism.MainNotions.G.GLWeightTheory.exponent_factorial_add_single (m : σ →₀ ℕ) (v : σ) (k : ℕ) :
    expFact (m + Finsupp.single v k) * (m v).factorial = expFact m * (m v + k).factorial := by sorry
