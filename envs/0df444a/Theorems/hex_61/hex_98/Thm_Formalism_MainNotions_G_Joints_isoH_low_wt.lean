-- Prove2me | Theorems.hex_61.hex_98.Thm_Formalism_MainNotions_G_Joints_isoH_low_wt
-- name    : Formalism.MainNotions.G.Joints.isoH_low_wt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:44:41.101394+00:00
-- url     : https://prove2.me/theorems/6198442a-95ab-55c4-bffe-ba9bc0c7aac7
-- title:
--   Joints: iso H low wt
-- statement:
--   The Joints construction uses the iso H low wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2039-L2049
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2039-L2049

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

theorem Formalism.MainNotions.G.Joints.isoH_low_wt (E : GLOps n K V) (h : GLRel E) (lam : Fin n → ℤ) (c d : Fin n) (hcd : d ≤ c)
    (mu : Fin n → ℤ) (hmu : htW mu < htW lam) (x : V) (hx : x ∈ weightSp E mu) :
    E c d x ∈ ⨆ (mu : Fin n → ℤ) (_ : htW mu < htW lam), weightSp E mu := by sorry
