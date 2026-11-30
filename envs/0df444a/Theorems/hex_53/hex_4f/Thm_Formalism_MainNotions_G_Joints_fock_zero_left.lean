-- Prove2me | Theorems.hex_53.hex_4f.Thm_Formalism_MainNotions_G_Joints_fock_zero_left
-- name    : Formalism.MainNotions.G.Joints.fock_zero_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:46:03.953128+00:00
-- url     : https://prove2.me/theorems/534f72e4-e5bf-5afd-b4d3-93de2c7c27ac
-- title:
--   Joints: fock zero left
-- statement:
--   The Joints construction uses the fock zero left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1471-L1472
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1471-L1472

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

theorem Formalism.MainNotions.G.Joints.fock_zero_left (G : MvPolynomial σ K) : fock (0 : MvPolynomial σ K) G = 0 := by sorry
