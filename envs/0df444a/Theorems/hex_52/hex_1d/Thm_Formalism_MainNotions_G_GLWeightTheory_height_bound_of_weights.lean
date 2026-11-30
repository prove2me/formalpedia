-- Prove2me | Theorems.hex_52.hex_1d.Thm_Formalism_MainNotions_G_GLWeightTheory_height_bound_of_weights
-- name    : Formalism.MainNotions.G.GLWeightTheory.height_bound_of_weights
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:36:42.653052+00:00
-- url     : https://prove2.me/theorems/521da1a5-b0d9-5a48-9b3c-ed3ceb835fa1
-- title:
--   GLWeight Theory: height bound of weights
-- statement:
--   The GLWeight Theory construction uses the height bound of weights property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/FrameChangePreservesMultidegree.lean#L184-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/FrameChangePreservesMultidegree.lean#L184-L250

import Definitions.hex_6b.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EBeta
import Definitions.hex_26.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FrameChangePreservesMultidegree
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

theorem Formalism.MainNotions.G.GLWeightTheory.height_bound_of_weights (hS : HSupp) (hC : HCop) : E1 := by sorry
