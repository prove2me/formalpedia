-- Prove2me | Theorems.hex_d2.hex_08.Thm_GlobalTheory_KroneckerLimit_tendsto_tsum_rowError
-- name    : GlobalTheory.KroneckerLimit.tendsto_tsum_rowError
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T17:56:06.290875+00:00
-- url     : https://prove2.me/theorems/d208099c-489b-4a43-acfd-7e49549a72bd
-- title:
--   Kronecker Limit: tendsto tsum row Error
-- statement:
--   The Kronecker Limit construction uses the tendsto tsum row Error property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/TendstoRealEisensteinSubPole.lean#L235-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/TendstoRealEisensteinSubPole.lean#L235-L245

import Mathlib
import Definitions.hex_de.hex_70.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_SummableAndAbsTsumSubIntegralLe
import Definitions.hex_ea.hex_21.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_TendstoRealEisensteinSubPole
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory Set
open scoped Real
open GlobalTheory GlobalTheory.KroneckerLimit

theorem GlobalTheory.KroneckerLimit.tendsto_tsum_rowError (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun s => ∑' m, rowError x y m s) (𝓝[>] 1) (𝓝 (∑' m, rowError x y m 1)) := by sorry
