-- Prove2me | Theorems.hex_c7.hex_11.Thm_Formalism_MainNotions_G_Joints_withTop_le_add_of_forall
-- name    : Formalism.MainNotions.G.Joints.withTop_le_add_of_forall
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:33:35.553058+00:00
-- url     : https://prove2.me/theorems/c711e6c0-8cfa-5037-a824-5ff70aaa26cf
-- title:
--   Joints: with Top le add of forall
-- statement:
--   The Joints construction uses the with Top le add of forall property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L958-L970
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L958-L970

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

theorem Formalism.MainNotions.G.Joints.withTop_le_add_of_forall {a b : WithTop ℤ} {D : ℤ}
    (h : ∀ k : ℤ, (k : WithTop ℤ) ≤ a → ((k - D : ℤ) : WithTop ℤ) ≤ b) : a ≤ b + (D : WithTop ℤ) := by sorry
