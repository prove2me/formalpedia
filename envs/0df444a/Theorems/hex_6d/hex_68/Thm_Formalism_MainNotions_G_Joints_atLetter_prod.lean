-- Prove2me | Theorems.hex_6d.hex_68.Thm_Formalism_MainNotions_G_Joints_atLetter_prod
-- name    : Formalism.MainNotions.G.Joints.atLetter_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:45:21.844135+00:00
-- url     : https://prove2.me/theorems/6d68d2c0-99c7-59f5-9db6-adc9db6a0bdf
-- title:
--   Joints: at Letter prod
-- statement:
--   The Joints construction uses the at Letter prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L339-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L339-L342

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints

theorem Formalism.MainNotions.G.Joints.atLetter_prod {r : ℕ} (M e : Fin r → ℕ) :
    ((atLetter () M).prod fun k j => (atLetter () e k).choose j) = ∏ a, (e a).choose (M a) := by sorry
