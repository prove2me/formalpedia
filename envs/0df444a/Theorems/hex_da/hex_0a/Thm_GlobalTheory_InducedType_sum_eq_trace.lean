-- Prove2me | Theorems.hex_da.hex_0a.Thm_GlobalTheory_InducedType_sum_eq_trace
-- name    : GlobalTheory.InducedType.sum_eq_trace
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T08:18:59.496171+00:00
-- url     : https://prove2.me/theorems/da0a245d-04ad-41c4-b5a1-836be0272fce
-- title:
--   Induced Type: sum eq trace
-- statement:
--   The Induced Type construction uses the sum eq trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InducedTypeThetaGenusOnePermutes.lean#L47-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InducedTypeThetaGenusOnePermutes.lean#L47-L53

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.InducedType
open Formalism.FrobeniusOrbits Formalism.MainNotions.UnusedSlot33.HK

theorem GlobalTheory.InducedType.sum_eq_trace (D : D7) : TraceMapNormalisation D := by sorry
