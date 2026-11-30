-- Prove2me | Theorems.hex_62.hex_a1.Thm_Formalism_MainNotions_G_Joints_wt_in_top
-- name    : Formalism.MainNotions.G.Joints.wt_in_top
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:50:41.690132+00:00
-- url     : https://prove2.me/theorems/62a19d99-172d-570e-bf03-5b3ccb290dd9
-- title:
--   Joints: wt in top
-- statement:
--   The Joints construction uses the wt in top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2460-L2472
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2460-L2472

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
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V)

theorem Formalism.MainNotions.G.Joints.wt_in_top [CharZero K] (lam nu : Fin n → ℤ) (w x : V) (hw : w ∈ weightSp E lam) (hx : x ∈ weightSp E nu)
    (hx0 : x ≠ 0) (hne : nu ≠ lam)
    (hmem : x ∈ Submodule.span K {w} ⊔ ⨆ (mu : Fin n → ℤ) (_ : htW mu < htW lam), weightSp E mu) :
    htW nu < htW lam := by sorry
