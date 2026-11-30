-- Prove2me | Theorems.hex_a4.hex_79.Thm_Formalism_MainNotions_G_Joints_Stab_inf
-- name    : Formalism.MainNotions.G.Joints.Stab_inf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:32:44.327353+00:00
-- url     : https://prove2.me/theorems/a4792786-919f-5a29-9529-47dfd6a40d15
-- title:
--   Joints: Stab inf
-- statement:
--   The Joints construction uses the Stab inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2409-L2410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2409-L2410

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
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V)

theorem Formalism.MainNotions.G.Joints.Stab_inf (A B : Submodule K V) (hA : Stab E A) (hB : Stab E B) : Stab E (A ⊓ B) := by sorry
