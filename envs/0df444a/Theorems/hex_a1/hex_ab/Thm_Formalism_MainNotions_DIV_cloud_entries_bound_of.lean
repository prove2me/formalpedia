-- Prove2me | Theorems.hex_a1.hex_ab.Thm_Formalism_MainNotions_DIV_cloud_entries_bound_of
-- name    : Formalism.MainNotions.DIV.cloud_entries_bound_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:20:05.847026+00:00
-- url     : https://prove2.me/theorems/a1ab0e8f-248e-5b40-b54e-66f27ddc7eee
-- title:
--   DIV: cloud entries bound of
-- statement:
--   The DIV construction uses the cloud entries bound of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/LogDiscriminantLeSquareSizeFamily.lean#L1590-L1604
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/LogDiscriminantLeSquareSizeFamily.lean#L1590-L1604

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
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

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
variable (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (hK : DV.KapDef D) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
include P hK h1 h2

theorem Formalism.MainNotions.DIV.cloud_entries_bound_of (Cn : ℝ) (hCn : 1 ≤ Cn) (τ : D.what₂.Tau) (i : Fin D.R.r) (hi : i.1 < D.R.k - 1) :
    -(Cn * ((D.R.r : ℝ) + D.R.t)) ≤ (DV.kapW D j τ i : ℝ) - DV.wSz D j τ ∧
      (DV.kapW D j τ i : ℝ) - DV.wSz D j τ ≤ L.Sc + Cn * ((D.R.r : ℝ) + D.R.t) := by sorry
