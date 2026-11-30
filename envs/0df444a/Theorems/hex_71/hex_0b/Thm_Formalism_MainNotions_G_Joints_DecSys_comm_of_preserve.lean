-- Prove2me | Theorems.hex_71.hex_0b.Thm_Formalism_MainNotions_G_Joints_DecSys_comm_of_preserve
-- name    : Formalism.MainNotions.G.Joints.DecSys.comm_of_preserve
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T07:17:50.376805+00:00
-- url     : https://prove2.me/theorems/710bc3b0-9418-5245-a3c8-df8f7fd351af
-- title:
--   Dec Sys: comm of preserve
-- statement:
--   The Dec Sys construction uses the comm of preserve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1257-L1269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1257-L1269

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
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {W : I → Submodule K V} {e : I → Module.End K V}

theorem Formalism.MainNotions.G.Joints.DecSys.comm_of_preserve (h : DecSys W e) (A : Module.End K V) (hA : ∀ mu, ∀ x ∈ W mu, A x ∈ W mu)
    (mu : I) (x : V) : A (e mu x) = e mu (A x) := by sorry
