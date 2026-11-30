-- Prove2me | Theorems.hex_64.hex_a5.Thm_Formalism_MainNotions_G_Joints_cr_of
-- name    : Formalism.MainNotions.G.Joints.cr_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:33:10.822496+00:00
-- url     : https://prove2.me/theorems/64a5857f-9b1a-5f25-b60a-5ceaff0527e6
-- title:
--   Joints: cr of
-- statement:
--   The Joints construction uses the cr of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2480-L2483
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2480-L2483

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
variable {n : ℕ} {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] (E : GLOps n K V)

theorem Formalism.MainNotions.G.Joints.cr_of (D : Formalism.BasicNotions.D7) (h2 : Formalism.MainNotions.CovariantDegrees.adm2 D) (hE : IsGLRep E) (P : Submodule K V) [FiniteDimensional K P]
    (hP : Stab E P) (W : Submodule K V) (hWP : W ≤ P) (hW : Stab E W) :
    ∃ W' : Submodule K V, W' ≤ P ∧ Stab E W' ∧ W ⊓ W' = ⊥ ∧ W ⊔ W' = P := by sorry
