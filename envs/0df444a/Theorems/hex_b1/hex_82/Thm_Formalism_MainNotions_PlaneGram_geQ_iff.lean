-- Prove2me | Theorems.hex_b1.hex_82.Thm_Formalism_MainNotions_PlaneGram_geQ_iff
-- name    : Formalism.MainNotions.PlaneGram.geQ_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:24:52.11317+00:00
-- url     : https://prove2.me/theorems/b18287bf-cbde-5e53-a4c0-a4cdc273b027
-- title:
--   Plane Gram: ge Q iff
-- statement:
--   The Plane Gram construction uses the ge Q iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrBase.lean#L92-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrBase.lean#L92-L93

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
open Formalism.MainNotions.G.GLWeightTheory
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.PlaneGram.geQ_iff (S : Formalism.MainNotions.G.UniformizedDVR p O) (x : Formalism.MainNotions.G.KK O) (t : ℝ) :
    Formalism.MainNotions.PlaneGramData.geQ (Formalism.MainNotions.G.vK p x) t ↔ ((t : ℝ) : WithTop ℝ) ≤ vR (vQ p S) x := by sorry
