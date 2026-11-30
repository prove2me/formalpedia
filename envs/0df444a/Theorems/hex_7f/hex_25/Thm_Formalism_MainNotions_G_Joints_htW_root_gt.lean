-- Prove2me | Theorems.hex_7f.hex_25.Thm_Formalism_MainNotions_G_Joints_htW_root_gt
-- name    : Formalism.MainNotions.G.Joints.htW_root_gt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:37:23.564677+00:00
-- url     : https://prove2.me/theorems/7f25a8d2-f7cf-4f8f-b949-30f79ecccc2c
-- title:
--   Joints: ht W root gt
-- statement:
--   The Joints construction uses the ht W root gt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1774-L1777
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1774-L1777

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
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.Joints.htW_root_gt (mu : Fin n → ℤ) (a b : Fin n) (hab : b < a) : htW (mu + rootW a b) < htW mu := by sorry
