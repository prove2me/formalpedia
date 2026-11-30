-- Prove2me | Theorems.hex_5d.hex_b5.Thm_GlobalTheory_FockDegreeGap_errors_le
-- name    : GlobalTheory.FockDegreeGap.errors_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:36:28.015318+00:00
-- url     : https://prove2.me/theorems/5db553e7-660d-5439-9b3f-fc78ff63fb5b
-- title:
--   Fock Degree Gap: errors le
-- statement:
--   The Fock Degree Gap construction uses the errors le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockDegreeGapBound.lean#L245-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockDegreeGapBound.lean#L245-L264

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OneLeLetterBlockLength
import Definitions.hex_01.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeGapBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
open GlobalTheory GlobalTheory.FockDegreeGap
variable {D : D7} {L : SizeData₂ D}

theorem GlobalTheory.FockDegreeGap.errors_le (h : SizesAt L) (P : ParameterChoice' D L) :
    (D.R.k : ℝ) * L.Sc ≤ L.sc.b ∧ (D.R.m : ℝ) * ((D.R.t : ℝ) + 1) * L.etaSz ≤ L.sc.b ∧
      (D.R.k : ℝ) * D.R.N D.R.m ≤ L.sc.b := by sorry
