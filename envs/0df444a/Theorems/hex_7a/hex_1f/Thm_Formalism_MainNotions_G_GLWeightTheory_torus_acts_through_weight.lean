-- Prove2me | Theorems.hex_7a.hex_1f.Thm_Formalism_MainNotions_G_GLWeightTheory_torus_acts_through_weight
-- name    : Formalism.MainNotions.G.GLWeightTheory.torus_acts_through_weight
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:19:32.989869+00:00
-- url     : https://prove2.me/theorems/7a1f8901-6b77-5fab-bfcd-2fc86a8b64b0
-- title:
--   GLWeight Theory: torus acts through weight
-- statement:
--   The GLWeight Theory construction uses the torus acts through weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/SpecialiseGenericMatrixInverse.lean#L18-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/SpecialiseGenericMatrixInverse.lean#L18-L46

import Definitions.hex_d6.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_GeneratedModuleWeightLemmaOfInterfaces
import Definitions.hex_63.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_SpecialiseGenericMatrixInverse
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

theorem Formalism.MainNotions.G.GLWeightTheory.torus_acts_through_weight : TorusActsThroughWeight := by sorry
