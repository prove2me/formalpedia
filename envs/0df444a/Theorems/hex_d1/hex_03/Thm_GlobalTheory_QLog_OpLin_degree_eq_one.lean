-- Prove2me | Theorems.hex_d1.hex_03.Thm_GlobalTheory_QLog_OpLin_degree_eq_one
-- name    : GlobalTheory.QLog.OpLin.degree_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:04:40.420755+00:00
-- url     : https://prove2.me/theorems/d1038027-dea3-55c3-97f5-b56615dfeb0a
-- title:
--   Op Lin: degree eq one
-- statement:
--   The Op Lin construction uses the degree eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffFormalGroupLawEvalPointsOfDegreeLeOne.lean#L14-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffFormalGroupLawEvalPointsOfDegreeLeOne.lean#L14-L35

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_3c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffFormalGroupLawEvalPointsOfDegreeLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.OpLin
variable {R : Type} [CommRing R]

theorem GlobalTheory.QLog.OpLin.degree_eq_one {σ : Type} [Fintype σ] {D : σ →₀ ℕ} (h : D.degree = 1) :
    ∃ s, D = Finsupp.single s 1 := by sorry
