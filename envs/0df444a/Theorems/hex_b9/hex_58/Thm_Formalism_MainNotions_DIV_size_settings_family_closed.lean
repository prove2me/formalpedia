-- Prove2me | Theorems.hex_b9.hex_58.Thm_Formalism_MainNotions_DIV_size_settings_family_closed
-- name    : Formalism.MainNotions.DIV.size_settings_family_closed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:53:49.861386+00:00
-- url     : https://prove2.me/theorems/b9583b73-1c23-5742-bd97-a6757163ed0e
-- title:
--   DIV: size settings family closed
-- statement:
--   The DIV construction uses the size settings family closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/LogDiscriminantLeSquareSizeFamily.lean#L1819-L1824
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/LogDiscriminantLeSquareSizeFamily.lean#L1819-L1824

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

theorem Formalism.MainNotions.DIV.size_settings_family_closed (𝒞 : Formalism.MainNotions.FamClass) :
    Formalism.MainNotions.Closed 𝒞 (fun Fm _ => Formalism.MainNotions.TuSize Fm → ∀ Cq : ℝ, Cq ≤ 2 * Fm.Ct + 5 →
      placeRankTwoOne.SlopeSettingFamily Fm (Fm.CYL + 1) Fm.CP Fm.eP Cq) := by sorry
