-- Prove2me | Theorems.hex_8f.hex_a2.Thm_Formalism_MainNotions_G_Joints_LGe_mul
-- name    : Formalism.MainNotions.G.Joints.LGe_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:26:48.511752+00:00
-- url     : https://prove2.me/theorems/8fa251f2-584a-4d1c-86fe-1457872e1f6e
-- title:
--   Joints: LGe mul
-- statement:
--   The Joints construction uses the LGe mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L857-L861
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L857-L861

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

theorem Formalism.MainNotions.G.Joints.LGe_mul {j k : ℤ} {f g : LaurentPolynomial B} (hf : LGe j f) (hg : LGe k g) : LGe (j + k) (f * g) := by sorry
