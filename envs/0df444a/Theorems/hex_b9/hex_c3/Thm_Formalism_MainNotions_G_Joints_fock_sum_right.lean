-- Prove2me | Theorems.hex_b9.hex_c3.Thm_Formalism_MainNotions_G_Joints_fock_sum_right
-- name    : Formalism.MainNotions.G.Joints.fock_sum_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:46:06.379506+00:00
-- url     : https://prove2.me/theorems/b9c3c3fb-3b37-5eb0-be6f-f44ab0c0218e
-- title:
--   Joints: fock sum right
-- statement:
--   The Joints construction uses the fock sum right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1489-L1493
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1489-L1493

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
variable {K : Type*} [Field K] {σ : Type*}

theorem Formalism.MainNotions.G.Joints.fock_sum_right {J : Type*} (s : Finset J) (F : MvPolynomial σ K) (G : J → MvPolynomial σ K) :
    fock F (∑ j ∈ s, G j) = ∑ j ∈ s, fock F (G j) := by sorry
