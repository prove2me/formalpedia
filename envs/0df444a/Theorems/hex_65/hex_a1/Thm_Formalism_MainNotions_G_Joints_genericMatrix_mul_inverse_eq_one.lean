-- Prove2me | Theorems.hex_65.hex_a1.Thm_Formalism_MainNotions_G_Joints_genericMatrix_mul_inverse_eq_one
-- name    : Formalism.MainNotions.G.Joints.genericMatrix_mul_inverse_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:33:01.185095+00:00
-- url     : https://prove2.me/theorems/65a17f8c-5c39-5ef1-8598-51431f76c4ab
-- title:
--   Joints: generic Matrix mul inverse eq one
-- statement:
--   The Joints construction uses the generic Matrix mul inverse eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L972-L987
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L972-L987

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

theorem Formalism.MainNotions.G.Joints.genericMatrix_mul_inverse_eq_one (R : Type*) [CommRing R] (n : ℕ) : gL R n * gLinv R n = 1 := by sorry
