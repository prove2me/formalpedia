-- Prove2me | Theorems.hex_63.hex_d6.Thm_Formalism_MainNotions_G_Joints_isoPol_locFin
-- name    : Formalism.MainNotions.G.Joints.isoPol_locFin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:45:18.947497+00:00
-- url     : https://prove2.me/theorems/63d6c18d-d3ab-527d-96e5-7cadfcb6a953
-- title:
--   Joints: iso Pol loc Fin
-- statement:
--   The Joints construction uses the iso Pol loc Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2327-L2344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2327-L2344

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

theorem Formalism.MainNotions.G.Joints.isoPol_locFin (LL : Letters ι) (S : Set ι) (x : MvPolynomial (ι × Fin r) K) :
    ∃ W : Submodule K (MvPolynomial (ι × Fin r) K), FiniteDimensional K W ∧ x ∈ W ∧
      ∀ a b, ∀ y ∈ W, glOps K r LL S a b y ∈ W := by sorry
