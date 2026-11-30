-- Prove2me | Theorems.hex_d4.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_pivot_pos
-- name    : GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.pivot_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:10:22.493947+00:00
-- url     : https://prove2.me/theorems/d4a408d7-3225-49e4-97a8-7f862ffbf115
-- title:
--   Gram Schmidt Flag: pivot pos
-- statement:
--   The Gram Schmidt Flag construction uses the pivot pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean#L207-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean#L207-L307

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

theorem GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.pivot_pos (j : ℕ) (h : Matrix (Fin N) (Fin N) ℂ) (hu : IsUnit h.det) (k : Fin N)
    (hnk : N - j ≤ (k : ℕ))
    (hA : ∀ i m : Fin N, (i : ℕ) < N - j →
      gramOf (sigForm N j) h i m = if i = m then ((sigForm N j i : ℝ) : ℂ) else 0) :
    0 < (gramOf (sigForm N j) h k k).re := by sorry
