-- Prove2me | Theorems.hex_68.hex_4c.Thm_Formalism_MainNotions_G_Joints_Kcol_hom
-- name    : Formalism.MainNotions.G.Joints.Kcol_hom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:41:55.215217+00:00
-- url     : https://prove2.me/theorems/684cfec5-0c24-5808-9401-f0abd06d8e17
-- title:
--   Joints: Kcol hom
-- statement:
--   The Joints construction uses the Kcol hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L653-L698
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L653-L698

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

theorem Formalism.MainNotions.G.Joints.Kcol_hom (R : Type*) [CommRing R] {N n : ℕ} (mu : Fin (N + 1) → Fin n → ℤ) (c : ℤ) :
    ∀ j, j ≤ N → ∀ J, HomD (fun i : Fin N => if i.val < j ∧ IsUsed mu c i then 1 else 0) (Kcol R mu c j J) := by sorry
