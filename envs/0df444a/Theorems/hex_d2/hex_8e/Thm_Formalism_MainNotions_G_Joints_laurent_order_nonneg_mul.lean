-- Prove2me | Theorems.hex_d2.hex_8e.Thm_Formalism_MainNotions_G_Joints_laurent_order_nonneg_mul
-- name    : Formalism.MainNotions.G.Joints.laurent_order_nonneg_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:20:47.810589+00:00
-- url     : https://prove2.me/theorems/d28e22a6-4f74-57b5-b316-e8117db26067
-- title:
--   Joints: laurent order nonneg mul
-- statement:
--   The Joints construction uses the laurent order nonneg mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L923-L924
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L923-L924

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

theorem Formalism.MainNotions.G.Joints.laurent_order_nonneg_mul {H G : MvPolynomial σ (LaurentPolynomial B)} (hH : PGe 0 H) (hG : PGe 0 G) : PGe 0 (H * G) := by sorry
