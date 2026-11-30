-- Prove2me | Theorems.hex_77.hex_3a.Thm_Formalism_MainNotions_DIV_SizeL3body_of_Set
-- name    : Formalism.MainNotions.DIV.SizeL3body_of_Set
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:19:08.530331+00:00
-- url     : https://prove2.me/theorems/773a9a45-d179-521d-9e5a-1d262967e415
-- title:
--   DIV: Size L3body of Set
-- statement:
--   The DIV construction uses the Size L3body of Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/LogDiscriminantLeSquareSizeFamily.lean#L623-L733
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/LogDiscriminantLeSquareSizeFamily.lean#L623-L733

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
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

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

theorem Formalism.MainNotions.DIV.SizeL3body_of_Set (D : D7) (L : SizeData₂ D) (Cn CP AP Cq Cs C6 : ℝ) (hCn : 0 ≤ Cn)
    (hSet : ∀ j, 1 ≤ j → j ≤ D.R.m → placeRankTwoOne.SizeSettingLemmaThree D L Cn CP AP Cq j (placeRankTwoOne.wI D j))
    (hSz : placeRankTwoOne.Sizes D L Cs) (hEta : Formalism.MainNotions.SizeEta L) :
    ∀ j ∈ SizeData₂.lifts D,
      (∑ τ : D.what₂.Tau, DV.wSz D j τ *
          (2 * placeRankTwoOne.qS D j * (2 * Real.log (placeRankTwoOne.rdK D) - Real.log D.host.rdE))) +
        2 * C6 * placeRankTwoOne.LL0 D L * placeRankTwoOne.normU D j (placeRankTwoOne.wI D j) + 2 * L.sc.b ≤ (6 + 8 * max C6 0 * (7 + Cn)) * L.B0 * Real.log (Real.log L.sc.x) := by sorry
