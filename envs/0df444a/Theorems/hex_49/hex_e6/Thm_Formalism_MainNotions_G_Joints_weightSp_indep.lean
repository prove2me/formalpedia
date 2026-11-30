-- Prove2me | Theorems.hex_49.hex_e6.Thm_Formalism_MainNotions_G_Joints_weightSp_indep
-- name    : Formalism.MainNotions.G.Joints.weightSp_indep
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:33:33.916729+00:00
-- url     : https://prove2.me/theorems/49e673a2-0eaf-587f-9ac6-6b54e339574a
-- title:
--   Joints: weight Sp indep
-- statement:
--   The Joints construction uses the weight Sp indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1831-L1843
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1831-L1843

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

theorem Formalism.MainNotions.G.Joints.weightSp_indep (E : GLOps n K V) [CharZero K] : iSupIndep (weightSp E) := by sorry
