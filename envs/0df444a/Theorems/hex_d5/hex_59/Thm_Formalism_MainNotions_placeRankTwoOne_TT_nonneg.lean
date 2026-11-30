-- Prove2me | Theorems.hex_d5.hex_59.Thm_Formalism_MainNotions_placeRankTwoOne_TT_nonneg
-- name    : Formalism.MainNotions.placeRankTwoOne.TT_nonneg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:07:52.063207+00:00
-- url     : https://prove2.me/theorems/d5594090-775f-5265-b5b2-7259250b99e1
-- title:
--   place Rank Two One: TT nonneg
-- statement:
--   The place Rank Two One construction uses the TT nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/PlaceRankTwoOne.lean#L173-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/PlaceRankTwoOne.lean#L173-L175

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

theorem Formalism.MainNotions.placeRankTwoOne.TT_nonneg (CP AP : ℝ) : 0 ≤ TT D large₂ CP AP := by sorry
