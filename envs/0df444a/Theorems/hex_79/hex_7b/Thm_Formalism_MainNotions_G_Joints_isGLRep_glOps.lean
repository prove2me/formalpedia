-- Prove2me | Theorems.hex_79.hex_7b.Thm_Formalism_MainNotions_G_Joints_isGLRep_glOps
-- name    : Formalism.MainNotions.G.Joints.isGLRep_glOps
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T07:07:14.639131+00:00
-- url     : https://prove2.me/theorems/797ba883-fa2e-4097-aac4-09717259b46a
-- title:
--   Joints: is GLRep gl Ops
-- statement:
--   The Joints construction uses the is GLRep gl Ops property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2348-L2350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2348-L2350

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

theorem Formalism.MainNotions.G.Joints.isGLRep_glOps (K : Type) [Field K] (ι : Type) [Fintype ι] (LL : Letters ι) (r : ℕ) (S : Set ι) :
    IsGLRep (glOps K r LL S) := by sorry
