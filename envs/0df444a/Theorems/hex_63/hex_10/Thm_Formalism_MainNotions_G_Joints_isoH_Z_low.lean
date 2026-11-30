-- Prove2me | Theorems.hex_63.hex_10.Thm_Formalism_MainNotions_G_Joints_isoH_Z_low
-- name    : Formalism.MainNotions.G.Joints.isoH_Z_low
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:45:19.619244+00:00
-- url     : https://prove2.me/theorems/63107076-eae3-53fe-a21a-8613db3ce1ec
-- title:
--   Joints: iso H Z low
-- statement:
--   The Joints construction uses the iso H Z low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1964-L1975
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1964-L1975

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

theorem Formalism.MainNotions.G.Joints.isoH_Z_low (E : GLOps n K V) (v : V) (c d : Fin n) (hcd : d ≤ c) :
    ∀ z ∈ isoH_Z E v, E c d z ∈ isoH_Z E v := by sorry
