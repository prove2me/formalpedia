-- Prove2me | Theorems.hex_d8.hex_4e.Thm_Formalism_MainNotions_G_GLWeightTheory_pie_alt_swap
-- name    : Formalism.MainNotions.G.GLWeightTheory.pie_alt_swap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:49:21.903979+00:00
-- url     : https://prove2.me/theorems/d84e3193-db8e-42eb-9ef9-30e78c627b98
-- title:
--   GLWeight Theory: pie alt swap
-- statement:
--   The GLWeight Theory construction uses the pie alt swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PositivityConditionHolds.lean#L61-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PositivityConditionHolds.lean#L61-L69

import Definitions.hex_ad.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PieAltApply
import Definitions.hex_a3.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PositivityConditionHolds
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

theorem Formalism.MainNotions.G.GLWeightTheory.pie_alt_swap (n : ℕ) (ga : Fin n → ℕ) {i j : Fin n} (hij : i ≠ j) :
    alt n (ga ∘ Equiv.swap i j) = - alt n ga := by sorry
