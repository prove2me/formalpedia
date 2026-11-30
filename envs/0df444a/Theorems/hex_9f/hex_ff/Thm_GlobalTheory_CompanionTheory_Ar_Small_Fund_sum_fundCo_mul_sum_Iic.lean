-- Prove2me | Theorems.hex_9f.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_Small_Fund_sum_fundCo_mul_sum_Iic
-- name    : GlobalTheory.CompanionTheory.Ar.Small.Fund.sum_fundCo_mul_sum_Iic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:04:26.53016+00:00
-- url     : https://prove2.me/theorems/9fff575e-6cb0-53c0-9ada-eb4a28d181cd
-- title:
--   Fund: sum fund Co mul sum Iic
-- statement:
--   The Fund construction uses the sum fund Co mul sum Iic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SumFundCoMulSumIic.lean#L30-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SumFundCoMulSumIic.lean#L30-L63

import Mathlib
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_fa.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SumFundCoMulSumIic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Small.Fund

theorem GlobalTheory.CompanionTheory.Ar.Small.Fund.sum_fundCo_mul_sum_Iic {N : ℕ} (f B : Fin N → ℝ) :
    ∑ i, fundCo f i * ∑ k ∈ Finset.Iic i, B k = ∑ k, f k * B k := by sorry
