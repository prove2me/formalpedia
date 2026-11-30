-- Prove2me | Theorems.hex_56.hex_29.Thm_Formalism_MainNotions_G_Joints_E_weight
-- name    : Formalism.MainNotions.G.Joints.E_weight
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:29:18.170052+00:00
-- url     : https://prove2.me/theorems/5629db3e-c894-4537-8de5-19572d9e9965
-- title:
--   Joints: E weight
-- statement:
--   The Joints construction uses the E weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1738-L1760
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1738-L1760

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
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.Joints.E_weight (E : GLOps n K V) (h : GLRel E) (a b : Fin n) (mu : Fin n → ℤ) (x : V)
    (hx : x ∈ weightSp E mu) : E a b x ∈ weightSp E (mu + rootW a b) := by sorry
