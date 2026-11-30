-- Prove2me | Theorems.hex_9d.hex_47.Thm_Formalism_MainNotions_G_Joints_stab_wt_decomp
-- name    : Formalism.MainNotions.G.Joints.stab_wt_decomp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:33:18.07487+00:00
-- url     : https://prove2.me/theorems/9d47f971-e2b8-577d-a3ce-146fa8a81796
-- title:
--   Joints: stab wt decomp
-- statement:
--   The Joints construction uses the stab wt decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1845-L1853
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1845-L1853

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

theorem Formalism.MainNotions.G.Joints.stab_wt_decomp (E : GLOps n K V) [CharZero K] (hwt : (⨆ mu : Fin n → ℤ, weightSp E mu) = ⊤)
    (W : Submodule K V) (hW : ∀ a, ∀ x ∈ W, E a a x ∈ W) (x : V) (hx : x ∈ W) :
    ∃ (T : Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → V), (∀ mu ∈ T, f mu ∈ weightSp E mu ∧ f mu ∈ W) ∧
      x = ∑ mu ∈ T, f mu := by sorry
