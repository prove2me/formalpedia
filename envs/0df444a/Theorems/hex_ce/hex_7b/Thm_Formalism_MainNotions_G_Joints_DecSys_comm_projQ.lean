-- Prove2me | Theorems.hex_ce.hex_7b.Thm_Formalism_MainNotions_G_Joints_DecSys_comm_projQ
-- name    : Formalism.MainNotions.G.Joints.DecSys.comm_projQ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:39:14.331917+00:00
-- url     : https://prove2.me/theorems/ce7bfddc-6c7c-5302-a02b-5e61ce8ff375
-- title:
--   Dec Sys: comm proj Q
-- statement:
--   The Dec Sys construction uses the comm proj Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1248-L1255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1248-L1255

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

theorem Formalism.MainNotions.G.Joints.DecSys.comm_projQ (h : DecSys W e) (Q : I → Prop) (A : Module.End K V)
    (hA : ∀ mu x, A (e mu x) = e mu (A x)) (x : V) : A (h.projQ Q x) = h.projQ Q (A x) := by sorry
