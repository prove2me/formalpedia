-- Prove2me | Theorems.hex_50.hex_9b.Thm_Formalism_MainNotions_G_Joints_colH_strip
-- name    : Formalism.MainNotions.G.Joints.colH_strip
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:05:26.218566+00:00
-- url     : https://prove2.me/theorems/509befe3-4710-4119-b690-db976df565c6
-- title:
--   Joints: col H strip
-- statement:
--   The Joints construction uses the col H strip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L463-L481
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L463-L481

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

theorem Formalism.MainNotions.G.Joints.colH_strip {n : ℕ} {nu mu : Fin n → ℤ} (h : ∀ a, nu a ≤ mu a) (c : ℤ) :
    colH mu c = colH nu c + (univ.filter fun a => nu a < c ∧ c ≤ mu a).card := by sorry
