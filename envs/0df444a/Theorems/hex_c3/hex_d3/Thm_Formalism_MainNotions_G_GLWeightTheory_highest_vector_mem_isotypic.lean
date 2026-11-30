-- Prove2me | Theorems.hex_c3.hex_d3.Thm_Formalism_MainNotions_G_GLWeightTheory_highest_vector_mem_isotypic
-- name    : Formalism.MainNotions.G.GLWeightTheory.highest_vector_mem_isotypic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:03:40.205724+00:00
-- url     : https://prove2.me/theorems/c3d3d10a-af5b-5de9-bba8-fe0725732d9b
-- title:
--   GLWeight Theory: highest vector mem isotypic
-- statement:
--   The GLWeight Theory construction uses the highest vector mem isotypic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/InvariantProjectionRangeTrivial.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/InvariantProjectionRangeTrivial.lean#L55-L57

import Definitions.hex_6f.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HomLatticeDividedPowerStable
import Definitions.hex_73.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionRangeTrivial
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
variable {n : ℕ} {K V V' : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

theorem Formalism.MainNotions.G.GLWeightTheory.highest_vector_mem_isotypic (E : GLOps n K V) (mu : Fin n → ℤ) (v : V) (hv : IsHWV E mu v) : v ∈ isoSub E mu := by sorry
