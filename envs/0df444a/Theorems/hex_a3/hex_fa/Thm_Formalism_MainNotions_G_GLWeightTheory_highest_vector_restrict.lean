-- Prove2me | Theorems.hex_a3.hex_fa.Thm_Formalism_MainNotions_G_GLWeightTheory_highest_vector_restrict
-- name    : Formalism.MainNotions.G.GLWeightTheory.highest_vector_restrict
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:10:29.110127+00:00
-- url     : https://prove2.me/theorems/a3fa6e8d-0a9e-59ac-ae02-55057537bd35
-- title:
--   GLWeight Theory: highest vector restrict
-- statement:
--   The GLWeight Theory construction uses the highest vector restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/EquivariantKillsCyclicOfZero.lean#L140-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/EquivariantKillsCyclicOfZero.lean#L140-L148

import Definitions.hex_73.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionRangeTrivial
import Definitions.hex_25.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EquivariantKillsCyclicOfZero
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

theorem Formalism.MainNotions.G.GLWeightTheory.highest_vector_restrict (E : GLOps n K V) (L : Submodule K V) (hL : IsSubrepresentation E L) (mu : Fin n → ℤ) (v : V) (hvL : v ∈ L)
    (hv : IsHWV E mu v) : IsHWV (restrictRepresentation E L hL) mu ⟨v, hvL⟩ := by sorry
