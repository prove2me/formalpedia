-- Prove2me | Theorems.hex_d5.hex_50.Thm_GlobalTheory_ConjSeries_coeff_taylor_of_hasSum
-- name    : GlobalTheory.ConjSeries.coeff_taylor_of_hasSum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:29:07.182252+00:00
-- url     : https://prove2.me/theorems/d5500003-f751-40a2-a329-571cf388b2aa
-- title:
--   Conj Series: coeff taylor of has Sum
-- statement:
--   The Conj Series construction uses the coeff taylor of has Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TaylorCoeffConjugateSeries.lean#L100-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TaylorCoeffConjugateSeries.lean#L100-L127

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_23.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorCoeffConjugateSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.ConjSeries
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem GlobalTheory.ConjSeries.coeff_taylor_of_hasSum (n : ℕ) :
    ∀ {f : (σ → ℂ) → ℂ} {c : (σ →₀ ℕ) → ℂ}, AnalyticAt ℂ f 0 →
    (∀ᶠ z in 𝓝 (0 : σ → ℂ), HasSum (fun α : σ →₀ ℕ => c α * ∏ j, z j ^ α j) (f z)) →
    ∀ m : σ →₀ ℕ, m.degree < n → MvPowerSeries.coeff m (GlobalTheory.taylor f) = c m := by sorry
