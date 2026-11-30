-- Prove2me | Theorems.hex_8e.hex_0a.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_exists_isFundamentalDomain_of_relIndex_ne_zero
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.exists_isFundamentalDomain_of_relIndex_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:40:07.397728+00:00
-- url     : https://prove2.me/theorems/8e0aefe2-f1b3-438f-a363-f2bd6911b64d
-- title:
--   Cmp: exists is Fundamental Domain of rel Index ne zero
-- statement:
--   The Cmp construction uses the exists is Fundamental Domain of rel Index ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsIsFundamentalDomainOfRelIndexNeZero.lean#L8-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsIsFundamentalDomainOfRelIndexNeZero.lean#L8-L75

import Mathlib
import Definitions.hex_4e.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsFundamentalDomainOfRelIndexNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Filter Topology
open scoped Pointwise ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp

theorem GlobalTheory.CompanionTheory.Ar.Cmp.exists_isFundamentalDomain_of_relIndex_ne_zero :
    ∀ (G X : Type) [Group G] [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]
      (μ : Measure X) [SMulInvariantMeasure G X μ] (Γ₀ Γ : Subgroup G) [Countable Γ] (s : Set X),
      Γ₀ ≤ Γ → Γ₀.relIndex Γ ≠ 0 → IsFundamentalDomain Γ s μ →
      ∃ t : Set X, IsFundamentalDomain Γ₀ t μ ∧ μ t = (Γ₀.relIndex Γ : ℝ≥0∞) * μ s := by sorry
