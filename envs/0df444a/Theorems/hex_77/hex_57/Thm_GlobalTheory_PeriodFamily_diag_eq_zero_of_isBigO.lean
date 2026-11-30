-- Prove2me | Theorems.hex_77.hex_57.Thm_GlobalTheory_PeriodFamily_diag_eq_zero_of_isBigO
-- name    : GlobalTheory.PeriodFamily.diag_eq_zero_of_isBigO
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:48:39.115208+00:00
-- url     : https://prove2.me/theorems/77573c9f-cc0d-5b12-b9ef-c42e91effe63
-- title:
--   Period Family: diag eq zero of is Big O
-- statement:
--   The Period Family construction uses the diag eq zero of is Big O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TaylorRemainderIsBigOAndTaylorFlat.lean#L32-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TaylorRemainderIsBigOAndTaylorFlat.lean#L32-L52

import Mathlib
import Definitions.hex_4a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GaussManinPeriods_87e8c78d9b49c53c
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_02.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConstantCoeffDpolyOfAdditiveTaylorPts
import Definitions.hex_58.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorRemainderIsBigOAndTaylorFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.PeriodFamily

theorem GlobalTheory.PeriodFamily.diag_eq_zero_of_isBigO {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (N : ℕ) {f : E → ℂ}
    {p : FormalMultilinearSeries ℂ E ℂ} (hp : HasFPowerSeriesAt f p 0)
    (hf : f =O[𝓝 0] fun z : E ↦ ‖z‖ ^ (N + 1)) (k : ℕ) : k ≤ N → ∀ y, (p k fun _ ↦ y) = 0 := by sorry
