-- Prove2me | Theorems.hex_d2.hex_0c.Thm_Formalism_MainNotions_G_GLWeightTheory_equivariant_image_highest_vector
-- name    : Formalism.MainNotions.G.GLWeightTheory.equivariant_image_highest_vector
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:03:18.148055+00:00
-- url     : https://prove2.me/theorems/d20c50b1-70d6-5e03-91d4-396ecdc13ed6
-- title:
--   GLWeight Theory: equivariant image highest vector
-- statement:
--   The GLWeight Theory construction uses the equivariant image highest vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/InvariantProjectionRangeTrivial.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/InvariantProjectionRangeTrivial.lean#L30-L37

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

theorem Formalism.MainNotions.G.GLWeightTheory.equivariant_image_highest_vector (E : GLOps n K V) (E' : GLOps n K V') (T : V →ₗ[K] V') (hT : IsEquivariantMap E E' T)
    (mu : Fin n → ℤ) (v : V) (hv : IsHWV E mu v) (h0 : T v ≠ 0) : IsHWV E' mu (T v) := by sorry
