-- Prove2me | Theorems.hex_74.hex_44.Thm_Formalism_MainNotions_placeRankTwoOne_degree_value_of_determinant
-- name    : Formalism.MainNotions.placeRankTwoOne.degree_value_of_determinant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:14:22.919164+00:00
-- url     : https://prove2.me/theorems/74440812-2422-5479-86e4-ef51a30952c9
-- title:
--   place Rank Two One: degree value of determinant
-- statement:
--   The place Rank Two One construction uses the degree value of determinant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/PlaceRankTwoOne.lean#L349-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/PlaceRankTwoOne.lean#L349-L351

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.placeRankTwoOne
open Formalism.BasicNotions NumberField IsDedekindDomain
variable (D : D7) (large₂ : SizeData₂ D) (X : DivX D) (Lc : Loc D X)

theorem Formalism.MainNotions.placeRankTwoOne.degree_value_of_determinant {D : D7} {large₂ : SizeData₂ D} {X : DivX D} {Lc : Loc D X} (h : PointsLemma D large₂ X Lc) : FrobeniusOrbitPlaceCount D large₂ X := by sorry
