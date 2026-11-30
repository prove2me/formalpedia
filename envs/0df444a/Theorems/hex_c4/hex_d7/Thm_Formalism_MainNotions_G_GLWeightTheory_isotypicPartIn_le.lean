-- Prove2me | Theorems.hex_c4.hex_d7.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypicPartIn_le
-- name    : Formalism.MainNotions.G.GLWeightTheory.isotypicPartIn_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:33:01.571507+00:00
-- url     : https://prove2.me/theorems/c4d77d23-4510-5600-982b-ece844ebd9be
-- title:
--   GLWeight Theory: isotypic Part In le
-- statement:
--   The GLWeight Theory construction uses the isotypic Part In le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectionCommutesOperators.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectionCommutesOperators.lean#L15-L18

import Definitions.hex_63.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_StableSubspaceCompleteReducibility
import Definitions.hex_68.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectionCommutesOperators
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
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V)

theorem Formalism.MainNotions.G.GLWeightTheory.isotypicPartIn_le (W : Submodule K V) (mu : Fin n → ℤ) : isotypicPartIn E W mu ≤ isoSub E mu := by sorry
