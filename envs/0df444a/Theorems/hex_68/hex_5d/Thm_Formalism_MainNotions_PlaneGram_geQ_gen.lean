-- Prove2me | Theorems.hex_68.hex_5d.Thm_Formalism_MainNotions_PlaneGram_geQ_gen
-- name    : Formalism.MainNotions.PlaneGram.geQ_gen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:22:47.520532+00:00
-- url     : https://prove2.me/theorems/685ddc7e-ae8c-515c-8bb9-9536dfb5cb17
-- title:
--   Plane Gram: ge Q gen
-- statement:
--   The Plane Gram construction uses the ge Q gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrBase.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrBase.lean#L14-L18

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

theorem Formalism.MainNotions.PlaneGram.geQ_gen (y : WithTop ℚ) (t : ℝ) :
    Formalism.MainNotions.PlaneGramData.geQ y t ↔ ((t : ℝ) : WithTop ℝ) ≤ y.map (fun q : ℚ => (q : ℝ)) := by sorry
