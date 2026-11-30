-- Prove2me | Theorems.hex_9c.hex_5d.Thm_Formalism_MainNotions_G_Joints_twistMat_neg_mul
-- name    : Formalism.MainNotions.G.Joints.twistMat_neg_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:46:02.753984+00:00
-- url     : https://prove2.me/theorems/9c5d351b-3554-5278-99bd-f991ffcfe217
-- title:
--   Joints: twist Mat neg mul
-- statement:
--   The Joints construction uses the twist Mat neg mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L992-L1005
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L992-L1005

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

theorem Formalism.MainNotions.G.Joints.twistMat_neg_mul (R : Type*) [CommRing R] (n : ℕ) (j : Fin n) :
    twistMat R n j (-1) * twistMat R n j 1 = 1 := by sorry
