-- Prove2me | Theorems.hex_7d.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_sigForm_mul_self
-- name    : GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.sigForm_mul_self
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:10:34.840462+00:00
-- url     : https://prove2.me/theorems/7d7c2a74-753c-4801-b247-330023b05613
-- title:
--   Gram Schmidt Flag: sig Form mul self
-- statement:
--   The Gram Schmidt Flag construction uses the sig Form mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean#L309-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean#L309-L311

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

theorem GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.sigForm_mul_self (N j : ℕ) (i : Fin N) : sigForm N j i * sigForm N j i = 1 := by sorry
