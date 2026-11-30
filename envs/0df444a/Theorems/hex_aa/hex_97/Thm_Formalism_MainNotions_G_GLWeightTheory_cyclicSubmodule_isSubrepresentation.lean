-- Prove2me | Theorems.hex_aa.hex_97.Thm_Formalism_MainNotions_G_GLWeightTheory_cyclicSubmodule_isSubrepresentation
-- name    : Formalism.MainNotions.G.GLWeightTheory.cyclicSubmodule_isSubrepresentation
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:58:40.158411+00:00
-- url     : https://prove2.me/theorems/aa971533-efcd-50b7-8e58-56e1889ce9fa
-- title:
--   GLWeight Theory: cyclic Submodule is Subrepresentation
-- statement:
--   The GLWeight Theory construction uses the cyclic Submodule is Subrepresentation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CyclicSubmoduleIsSubrepresentation.lean#L34-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CyclicSubmoduleIsSubrepresentation.lean#L34-L47

import Definitions.hex_68.hex_91.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_OperatorsKillInvariantProjection
import Definitions.hex_4f.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CyclicSubmoduleIsSubrepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.cyclicSubmodule_isSubrepresentation {n : ℕ} {K V : Type} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V) (v : V) :
    IsSubrepresentation E (cyclicSubmodule E v) := by sorry
