-- Prove2me | Theorems.hex_78.hex_08.Thm_Formalism_MainNotions_G_Joints_umon_comm
-- name    : Formalism.MainNotions.G.Joints.umon_comm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:33:18.068319+00:00
-- url     : https://prove2.me/theorems/78081ac6-f571-573a-bfb5-770a987cd4a8
-- title:
--   Joints: umon comm
-- statement:
--   The Joints construction uses the umon comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1277-L1287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1277-L1287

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
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.Joints.umon_comm (E : GLOps n K V) (A : Module.End K V) (hA : ∀ a b x, A (E a b x) = E a b (A x))
    (u : Module.End K V) (hu : u ∈ Umon E) (x : V) : A (u x) = u (A x) := by sorry
