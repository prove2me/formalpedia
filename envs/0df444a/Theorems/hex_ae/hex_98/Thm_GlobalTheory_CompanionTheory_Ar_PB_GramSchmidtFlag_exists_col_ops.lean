-- Prove2me | Theorems.hex_ae.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_exists_col_ops
-- name    : GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.exists_col_ops
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:10:06.715104+00:00
-- url     : https://prove2.me/theorems/ae98df32-4ee4-4ed3-9f79-5b510698de41
-- title:
--   Gram Schmidt Flag: exists col ops
-- statement:
--   The Gram Schmidt Flag construction uses the exists col ops property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean#L313-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean#L313-L349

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

theorem GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.exists_col_ops (N j : ℕ) (g : Matrix (Fin N) (Fin N) ℂ) (hg : InFlagDomain N j g) :
    ∀ k, k ≤ N → ∃ c : Matrix (Fin N) (Fin N) ℂ, c.BlockTriangular id ∧ IsUnit c.det ∧
      ∀ i m : Fin N, (i : ℕ) < k →
        gramOf (sigForm N j) (g * c) i m = if i = m then ((sigForm N j i : ℝ) : ℂ) else 0 := by sorry
