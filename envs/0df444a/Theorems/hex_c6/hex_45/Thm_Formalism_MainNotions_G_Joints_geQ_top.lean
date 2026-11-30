-- Prove2me | Theorems.hex_c6.hex_45.Thm_Formalism_MainNotions_G_Joints_geQ_top
-- name    : Formalism.MainNotions.G.Joints.geQ_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T07:26:07.927056+00:00
-- url     : https://prove2.me/theorems/c645b1d9-6244-4573-a3be-7acd980255e2
-- title:
--   Joints: ge Q top
-- statement:
--   The Joints construction uses the ge Q top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L210-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L210-L212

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
open Formalism.MainNotions.G MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.G.Joints.geQ_top (t : ℝ) : Formalism.MainNotions.PlaneGramData.geQ (⊤ : WithTop ℚ) t := by sorry
