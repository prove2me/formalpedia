-- Prove2me | Theorems.hex_7b.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_PB_tendsto_limUnder_of_cauchy_rate
-- name    : GlobalTheory.CompanionTheory.Ar.PB.tendsto_limUnder_of_cauchy_rate
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:51:07.89069+00:00
-- url     : https://prove2.me/theorems/7bdde168-0aff-4d16-9937-4a730ac40bf8
-- title:
--   PB: tendsto lim Under of cauchy rate
-- statement:
--   The PB construction uses the tendsto lim Under of cauchy rate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TendstoLimUnderOfCauchyRate.lean#L7-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TendstoLimUnderOfCauchyRate.lean#L7-L34

import Mathlib
import Definitions.hex_bd.hex_36.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TendstoLimUnderOfCauchyRate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB

theorem GlobalTheory.CompanionTheory.Ar.PB.tendsto_limUnder_of_cauchy_rate :
    ∀ (f δ : ℝ → ℝ) (t₁ : ℝ), 0 < t₁ → Filter.Tendsto δ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) →
      (∀ t t', 0 < t' → t' ≤ t → t ≤ t₁ → |f t - f t'| ≤ δ t) →
      Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0))
          (nhds (Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) f)) ∧
        ∀ t, 0 < t → t ≤ t₁ → |f t - Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) f| ≤ δ t := by sorry
