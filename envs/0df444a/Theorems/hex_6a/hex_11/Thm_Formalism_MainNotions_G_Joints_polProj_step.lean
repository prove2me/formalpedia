-- Prove2me | Theorems.hex_6a.hex_11.Thm_Formalism_MainNotions_G_Joints_polProj_step
-- name    : Formalism.MainNotions.G.Joints.polProj_step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:33:24.598966+00:00
-- url     : https://prove2.me/theorems/6a11f376-0475-5d7c-b9e7-4bbc84c2f690
-- title:
--   Joints: pol Proj step
-- statement:
--   The Joints construction uses the pol Proj step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1395-L1412
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1395-L1412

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
variable {K : Type*} [Field K] {ι : Type*} {r : ℕ}

theorem Formalism.MainNotions.G.Joints.polProj_step (d : ι → ℕ) (l : ι) (a b : Fin r) (m : ι × Fin r →₀ ℕ) (c : K) :
    polProj K d (X (l, a) * pderiv (l, b) (monomial m c)) =
      if (∀ i, multideg m i = d i) then X (l, a) * pderiv (l, b) (monomial m c) else 0 := by sorry
