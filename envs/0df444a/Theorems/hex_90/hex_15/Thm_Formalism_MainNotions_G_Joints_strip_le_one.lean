-- Prove2me | Theorems.hex_90.hex_15.Thm_Formalism_MainNotions_G_Joints_strip_le_one
-- name    : Formalism.MainNotions.G.Joints.strip_le_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:33:20.734086+00:00
-- url     : https://prove2.me/theorems/901584fa-a2e0-55f8-b9bd-3cf9541b3fe1
-- title:
--   Joints: strip le one
-- statement:
--   The Joints construction uses the strip le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L483-L491
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L483-L491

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

theorem Formalism.MainNotions.G.Joints.strip_le_one {n : ℕ} {nu mu : Fin n → ℤ} {b : ℕ} (hs : HStrip nu mu b) (hd : Dominant mu) (c : ℤ) :
    (univ.filter fun a => nu a < c ∧ c ≤ mu a).card ≤ 1 := by sorry
