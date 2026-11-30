-- Prove2me | Theorems.hex_c1.hex_f5.Thm_Formalism_MainNotions_G_Joints_geQ_vK_pow_mul
-- name    : Formalism.MainNotions.G.Joints.geQ_vK_pow_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:20:32.99457+00:00
-- url     : https://prove2.me/theorems/c1f5cff6-d6db-56a9-bc27-05db86409c1c
-- title:
--   Joints: ge Q v K pow mul
-- statement:
--   The Joints construction uses the ge Q v K pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L110-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L110-L121

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.G.Joints.geQ_vK_pow_mul {p : ℕ} (S : UniformizedDVR p O) (c : ℕ) (o : O) :
    Formalism.MainNotions.PlaneGramData.geQ (vK p ((p : KK O) ^ c * algebraMap O (KK O) o)) (c : ℝ) := by sorry
