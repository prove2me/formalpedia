-- Prove2me | Theorems.hex_66.hex_fb.Thm_Formalism_MainNotions_G_Joints_isoSub_map_of_comm
-- name    : Formalism.MainNotions.G.Joints.isoSub_map_of_comm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T07:03:42.07265+00:00
-- url     : https://prove2.me/theorems/66fbd773-c841-4565-b27e-f82e825b2b39
-- title:
--   Joints: iso Sub map of comm
-- statement:
--   The Joints construction uses the iso Sub map of comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1289-L1313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1289-L1313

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

theorem Formalism.MainNotions.G.Joints.isoSub_map_of_comm (E : GLOps n K V) (A : Module.End K V) (hA : ∀ a b x, A (E a b x) = E a b (A x))
    (mu : Fin n → ℤ) : ∀ x ∈ isoSub E mu, A x ∈ isoSub E mu := by sorry
