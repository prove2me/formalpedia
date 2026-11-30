-- Prove2me | Theorems.hex_b3.hex_a1.Thm_Formalism_MainNotions_G_Joints_PGe_add
-- name    : Formalism.MainNotions.G.Joints.PGe_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:42:30.099119+00:00
-- url     : https://prove2.me/theorems/b3a1fee3-1636-5564-8837-34a1da0fba1b
-- title:
--   Joints: PGe add
-- statement:
--   The Joints construction uses the PGe add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L894-L896
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L894-L896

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
variable {B : Type*} [CommRing B]
variable {σ : Type*}

theorem Formalism.MainNotions.G.Joints.PGe_add {k : ℤ} {H G : MvPolynomial σ (LaurentPolynomial B)} (hH : PGe k H) (hG : PGe k G) :
    PGe k (H + G) := by sorry
