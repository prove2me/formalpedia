-- Prove2me | Theorems.hex_6d.hex_8e.Thm_Formalism_MainNotions_G_Joints_deg_sum
-- name    : Formalism.MainNotions.G.Joints.deg_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:44:19.048117+00:00
-- url     : https://prove2.me/theorems/6d8efeaa-c5fd-5a74-afd4-c05083f9a9b5
-- title:
--   Joints: deg sum
-- statement:
--   The Joints construction uses the deg sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1072-L1079
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1072-L1079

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

theorem Formalism.MainNotions.G.Joints.deg_sum {ι : Type*} [Fintype ι] {n : ℕ} (V : Finset ι) (m : ι × Fin n →₀ ℕ) :
    ∑ v ∈ m.support, (if v.1 ∈ V then 1 else 0) * m v = ∑ i ∈ V, multideg m i := by sorry
