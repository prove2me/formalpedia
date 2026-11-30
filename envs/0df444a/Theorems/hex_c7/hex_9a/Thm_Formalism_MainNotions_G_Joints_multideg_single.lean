-- Prove2me | Theorems.hex_c7.hex_9a.Thm_Formalism_MainNotions_G_Joints_multideg_single
-- name    : Formalism.MainNotions.G.Joints.multideg_single
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:12:37.60446+00:00
-- url     : https://prove2.me/theorems/c79a408a-c771-4b93-af76-05bfa42c1d86
-- title:
--   Joints: multideg single
-- statement:
--   The Joints construction uses the multideg single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1335-L1349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1335-L1349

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
variable {K : Type*} [Field K] {ι : Type*} {r : ℕ}

theorem Formalism.MainNotions.G.Joints.multideg_single (l : ι) (c : Fin r) (i : ι) :
    multideg (Finsupp.single (l, c) 1) i = if l = i then 1 else 0 := by sorry
