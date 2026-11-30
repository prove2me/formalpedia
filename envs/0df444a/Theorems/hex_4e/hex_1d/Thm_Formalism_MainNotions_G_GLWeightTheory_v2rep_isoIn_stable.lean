-- Prove2me | Theorems.hex_4e.hex_1d.Thm_Formalism_MainNotions_G_GLWeightTheory_v2rep_isoIn_stable
-- name    : Formalism.MainNotions.G.GLWeightTheory.v2rep_isoIn_stable
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:10:55.057044+00:00
-- url     : https://prove2.me/theorems/4e1d3b76-0d5c-4aef-b540-84ea5063f0d7
-- title:
--   GLWeight Theory: v2rep iso In stable
-- statement:
--   The GLWeight Theory construction uses the v2rep iso In stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/V2repResIsGLRep.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/V2repResIsGLRep.lean#L20-L30

import Definitions.hex_6f.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_V2repExistsHwv
import Definitions.hex_38.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_V2repResIsGLRep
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
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.GLWeightTheory.v2rep_isoIn_stable (E : GLOps n K V) (W : Submodule K V) (mu : Fin n → ℤ) :
    IsStableUnderOperators E (isotypicPartIn E W mu) := by sorry
