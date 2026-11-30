-- Prove2me | Theorems.hex_b3.hex_70.Thm_Formalism_MainNotions_G_Joints_atLetter_sub
-- name    : Formalism.MainNotions.G.Joints.atLetter_sub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:45:21.305378+00:00
-- url     : https://prove2.me/theorems/b370b2a3-4352-5938-aeff-371f2bb187ac
-- title:
--   Joints: at Letter sub
-- statement:
--   The Joints construction uses the at Letter sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L344-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L344-L348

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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints

theorem Formalism.MainNotions.G.Joints.atLetter_sub {r : ℕ} (M e : Fin r → ℕ) :
    atLetter () e - atLetter () M = atLetter () fun a => e a - M a := by sorry
