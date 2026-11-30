-- Prove2me | Theorems.hex_8d.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_step
-- name    : GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.step
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:10:30.386597+00:00
-- url     : https://prove2.me/theorems/8d3532f6-7e80-4507-8603-74cdd38bf371
-- title:
--   Gram Schmidt Flag: step
-- statement:
--   The Gram Schmidt Flag construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean#L76-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean#L76-L144

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_38.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsOpenFlagDomainNondegenerateMinors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open Matrix
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag
variable {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.step (d : Fin N → ℝ) (hd : ∀ i, d i * d i = 1) (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : A.IsHermitian) (k : Fin N)
    (hk : ∀ i m, i < k → A i m = if i = m then (d i : ℂ) else 0)
    (hr : 0 < d k * (A k k).re) :
    ∃ E : Matrix (Fin N) (Fin N) ℂ, E.BlockTriangular id ∧ IsUnit E.det ∧
      ∀ i m, i ≤ k → (Eᴴ * A * E) i m = if i = m then (d i : ℂ) else 0 := by sorry
