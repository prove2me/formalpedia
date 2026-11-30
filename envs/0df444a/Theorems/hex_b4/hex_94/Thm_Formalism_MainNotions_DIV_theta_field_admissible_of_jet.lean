-- Prove2me | Theorems.hex_b4.hex_94.Thm_Formalism_MainNotions_DIV_theta_field_admissible_of_jet
-- name    : Formalism.MainNotions.DIV.theta_field_admissible_of_jet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:12:35.019887+00:00
-- url     : https://prove2.me/theorems/b4940a95-ef01-5473-938d-4c9d3048103b
-- title:
--   DIV: theta field admissible of jet
-- statement:
--   The DIV construction uses the theta field admissible of jet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/LogDiscriminantLeSquareSizeFamily.lean#L189-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/LogDiscriminantLeSquareSizeFamily.lean#L189-L193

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
variable {D : D7} (L : SizeData₂ D) {V : DivX D} {Lc : placeRankTwoOne.Loc D V} (X : sizeConstantAtParamsWeight.Loc D V Lc)

theorem Formalism.MainNotions.DIV.theta_field_admissible_of_jet {P : ModuliIntegralCharts.Prov D} (T : TieJet X P) (CP AP Crr : ℝ) (hR : 2 ≤ Crr) (hC : 16 ≤ CP)
    (hA : 7 ≤ AP) (h : ModuliIntegralCharts.LinkConditions D P) (hr : FieldSizeClauses L X CP AP Crr) :
    sizeConstantAtParamsWeight.adm5 D L V Lc X CP AP Crr := by sorry
