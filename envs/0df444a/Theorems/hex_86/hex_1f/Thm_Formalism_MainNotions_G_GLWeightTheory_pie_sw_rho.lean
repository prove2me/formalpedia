-- Prove2me | Theorems.hex_86.hex_1f.Thm_Formalism_MainNotions_G_GLWeightTheory_pie_sw_rho
-- name    : Formalism.MainNotions.G.GLWeightTheory.pie_sw_rho
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:33:01.363447+00:00
-- url     : https://prove2.me/theorems/861f694e-56ab-502b-a192-15c37c0a2716
-- title:
--   GLWeight Theory: pie sw rho
-- statement:
--   The GLWeight Theory construction uses the pie sw rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PositivityConditionHolds.lean#L45-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PositivityConditionHolds.lean#L45-L59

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

theorem Formalism.MainNotions.G.GLWeightTheory.pie_sw_rho {n : ℕ} (mu : Fin n → ℕ) {j : Fin n} (h : 0 < j.val) (h1 : 1 ≤ mu j) :
    pie_sw mu j + rhoN n = (mu + rhoN n) ∘ Equiv.swap (pie_pr j) j := by sorry
