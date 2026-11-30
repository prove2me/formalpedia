-- Prove2me | Theorems.hex_c4.hex_2a.Thm_Formalism_MainNotions_G_Joints_PGe_sum
-- name    : Formalism.MainNotions.G.Joints.PGe_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:26:27.337538+00:00
-- url     : https://prove2.me/theorems/c42ab813-88ed-4b97-805c-b0ad6e30b2a7
-- title:
--   Joints: PGe sum
-- statement:
--   The Joints construction uses the PGe sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L898-L900
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L898-L900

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
variable {B : Type*} [CommRing B]
variable {σ : Type*}

theorem Formalism.MainNotions.G.Joints.PGe_sum {α : Type*} (s : Finset α) (f : α → MvPolynomial σ (LaurentPolynomial B)) (k : ℤ)
    (h : ∀ i ∈ s, PGe k (f i)) : PGe k (∑ i ∈ s, f i) := by sorry
