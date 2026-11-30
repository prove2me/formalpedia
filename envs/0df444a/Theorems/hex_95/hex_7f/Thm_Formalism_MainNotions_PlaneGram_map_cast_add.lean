-- Prove2me | Theorems.hex_95.hex_7f.Thm_Formalism_MainNotions_PlaneGram_map_cast_add
-- name    : Formalism.MainNotions.PlaneGram.map_cast_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:24:21.650927+00:00
-- url     : https://prove2.me/theorems/957f3930-509b-5273-b937-19b17aa6c22d
-- title:
--   Plane Gram: map cast add
-- statement:
--   The Plane Gram construction uses the map cast add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrBase.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrBase.lean#L26-L33

import Definitions.hex_87.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_LiftBoundOfHypotheses
import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram

theorem Formalism.MainNotions.PlaneGram.map_cast_add (a : WithTop ℚ) (q : ℚ) :
    (a + (q : WithTop ℚ)).map (fun q : ℚ => (q : ℝ)) = a.map (fun q : ℚ => (q : ℝ)) + (((q : ℚ) : ℝ) : WithTop ℝ) := by sorry
