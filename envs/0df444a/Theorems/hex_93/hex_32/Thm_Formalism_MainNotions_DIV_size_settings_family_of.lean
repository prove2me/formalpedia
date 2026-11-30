-- Prove2me | Theorems.hex_93.hex_32.Thm_Formalism_MainNotions_DIV_size_settings_family_of
-- name    : Formalism.MainNotions.DIV.size_settings_family_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:19:41.936137+00:00
-- url     : https://prove2.me/theorems/93322007-66c4-5b79-8bb5-4a15e34e2873
-- title:
--   DIV: size settings family of
-- statement:
--   The DIV construction uses the size settings family of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/LogDiscriminantLeSquareSizeFamily.lean#L1743-L1796
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/LogDiscriminantLeSquareSizeFamily.lean#L1743-L1796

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

theorem Formalism.MainNotions.DIV.size_settings_family_of {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (hTu : Formalism.MainNotions.TuSize Fm) (CP AP Cq : ℝ)
    (h0 : ∀ x (_ : Fm.x1 < x) (i : Fm.Ix x), 0 ≤ placeRankTwoOne.PP (Fm.D x i) (Fm.L x i) CP AP)
    (hPP : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), placeRankTwoOne.PP (Fm.D x i) (Fm.L x i) CP AP ≤ (Fm.parT x hx i).PP)
    (hCq : Cq ≤ 2 * Fm.Ct + 5) (hCb : Fm.Ct ≤ Fm.Cb) (hCP3 : 10 ^ 3 ≤ CP) (hAP : 12 ≤ AP) :
    placeRankTwoOne.SlopeSettingFamily Fm (Fm.CYL + 1) CP AP Cq := by sorry
