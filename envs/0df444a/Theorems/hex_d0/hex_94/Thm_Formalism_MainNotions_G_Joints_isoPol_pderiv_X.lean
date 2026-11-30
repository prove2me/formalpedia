-- Prove2me | Theorems.hex_d0.hex_94.Thm_Formalism_MainNotions_G_Joints_isoPol_pderiv_X
-- name    : Formalism.MainNotions.G.Joints.isoPol_pderiv_X
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:45:19.563874+00:00
-- url     : https://prove2.me/theorems/d0949443-6333-51a1-bacb-269ba0f28835
-- title:
--   Joints: iso Pol pderiv X
-- statement:
--   The Joints construction uses the iso Pol pderiv X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2222-L2230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2222-L2230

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
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {r : ℕ}

theorem Formalism.MainNotions.G.Joints.isoPol_pderiv_X (l l' : ι) (b c : Fin r) :
    pderiv (l', b) (X (l, c) : MvPolynomial (ι × Fin r) K) = if l' = l ∧ c = b then 1 else 0 := by sorry
