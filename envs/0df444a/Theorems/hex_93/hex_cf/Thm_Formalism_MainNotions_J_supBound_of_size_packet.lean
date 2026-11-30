-- Prove2me | Theorems.hex_93.hex_cf.Thm_Formalism_MainNotions_J_supBound_of_size_packet
-- name    : Formalism.MainNotions.J.supBound_of_size_packet
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:10:12.853841+00:00
-- url     : https://prove2.me/theorems/93cf5dc8-3f10-5da5-8956-09ab29a35bf7
-- title:
--   J: sup Bound of size packet
-- statement:
--   The J construction uses the sup Bound of size packet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLb.lean#L181-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLb.lean#L181-L223

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_95.hex_84.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.FrobeniusOrbits

theorem Formalism.MainNotions.J.supBound_of_size_packet (D : D7) (large₂ : SizeData₂ D) (X : DivX D) (Lc : placeRankTwoOne.Loc D X) (Cs : ℝ)
    (h : flipTwoThree.ThetaSupremumBound D) (hT : SupTie D X Lc) (hS : SupSize D large₂ Cs) (hv : 0 ≤ D.host.v) (hCs : 0 ≤ Cs) :
    placeRankTwoOne.ThetaSupBound D large₂ X Lc Cs := by sorry
