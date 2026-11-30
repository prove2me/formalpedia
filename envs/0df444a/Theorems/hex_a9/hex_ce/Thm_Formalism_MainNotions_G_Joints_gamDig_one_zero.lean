-- Prove2me | Theorems.hex_a9.hex_ce.Thm_Formalism_MainNotions_G_Joints_gamDig_one_zero
-- name    : Formalism.MainNotions.G.Joints.gamDig_one_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:44:19.382173+00:00
-- url     : https://prove2.me/theorems/a9ce89fa-4479-5d8f-96d0-97f819dbea5b
-- title:
--   Joints: gam Dig one zero
-- statement:
--   The Joints construction uses the gam Dig one zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L229-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L229-L233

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
open Formalism.MainNotions.G MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.G.Joints.gamDig_one_zero {r : ℕ} (be : Fin r → ℕ) : Formalism.MainNotions.PlaneGramData.gamDig 1 (fun _ : Fin r => 0) be = 1 := by sorry
