-- Prove2me | Theorems.hex_9d.hex_e1.Thm_Formalism_MainNotions_G_Joints_crRes_weight
-- name    : Formalism.MainNotions.G.Joints.crRes_weight
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:44:11.742628+00:00
-- url     : https://prove2.me/theorems/9de1ed30-5d4a-5880-b0bb-f2e4b11d1eb7
-- title:
--   Joints: cr Res weight
-- statement:
--   The Joints construction uses the cr Res weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2114-L2125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2114-L2125

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {n : ℕ} {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.Joints.crRes_weight (E : GLOps n K V) (P : Submodule K V) (hP : Stab E P) (mu : Fin n → ℤ) (y : P)
    (hy : (y : V) ∈ weightSp E mu) : y ∈ weightSp (crRes E P hP) mu := by sorry
