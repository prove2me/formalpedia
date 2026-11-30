-- Prove2me | Theorems.hex_88.hex_25.Thm_Formalism_MainNotions_DIV_size_parameter_bounds_of
-- name    : Formalism.MainNotions.DIV.size_parameter_bounds_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:21:16.314381+00:00
-- url     : https://prove2.me/theorems/88254e76-0f49-4152-8cb7-dc2c080c7034
-- title:
--   DIV: size parameter bounds of
-- statement:
--   The DIV construction uses the size parameter bounds of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/LogDiscriminantLeSquareSizeFamily.lean#L807-L922
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/LogDiscriminantLeSquareSizeFamily.lean#L807-L922

import Mathlib
import Definitions.hex_d5.hex_36.Def_Formalism_SharpRestriction_Divisibility_FlipOneTwo
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_81.hex_71.Def_Formalism_GelfandTransference_HadamardGelfand_Transference
import Definitions.hex_28.hex_80.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_LogDiscriminantLeSquareSizeFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions

theorem Formalism.MainNotions.DIV.size_parameter_bounds_of (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (T : ParamsT D L P) (CP AP : ℝ)
    (h0 : 0 ≤ placeRankTwoOne.PP D L CP AP) (hPP : placeRankTwoOne.PP D L CP AP ≤ T.PP) (hCb : L.Ct ≤ T.Cb) :
    4 * placeRankTwoOne.TT D L CP AP ^ 2 ≤ LevelStarExponents.h0 L ∧
    placeRankTwoOne.PP D L CP AP * placeRankTwoOne.TT D L CP AP * (D.R.r : ℝ) * (D.R.f : ℝ) ^ 2 * (D.R.m : ℝ) ^ 2 * D.R.k * placeRankTwoOne.dimY D
      ≤ LevelStarExponents.h0 L ∧
    placeRankTwoOne.PP D L CP AP ^ 2 * (D.R.r : ℝ) * D.R.m * D.R.k * (placeRankTwoOne.dimY D : ℝ) ^ 3 ≤ L.sc.b ∧
    placeRankTwoOne.PP D L CP AP * placeRankTwoOne.TT D L CP AP * (placeRankTwoOne.dimY D : ℝ) ^ 2 * Real.log L.sc.b ≤ L.sc.b ∧
    placeRankTwoOne.PP D L CP AP * Real.sqrt L.sc.b ≤ L.sc.b := by sorry
