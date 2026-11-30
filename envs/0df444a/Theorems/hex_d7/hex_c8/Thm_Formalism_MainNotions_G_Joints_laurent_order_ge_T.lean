-- Prove2me | Theorems.hex_d7.hex_c8.Thm_Formalism_MainNotions_G_Joints_laurent_order_ge_T
-- name    : Formalism.MainNotions.G.Joints.laurent_order_ge_T
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:33:29.239288+00:00
-- url     : https://prove2.me/theorems/d7c8881f-1755-58b6-8309-117e398fd603
-- title:
--   Joints: laurent order ge T
-- statement:
--   The Joints construction uses the laurent order ge T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L870-L875
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L870-L875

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

theorem Formalism.MainNotions.G.Joints.laurent_order_ge_T (k : ℤ) : LGe k (LaurentPolynomial.T k : LaurentPolynomial B) := by sorry
