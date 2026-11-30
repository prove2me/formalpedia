-- Prove2me | Theorems.hex_c4.hex_8c.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_mul_elem_apply
-- name    : GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.mul_elem_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:10:06.240129+00:00
-- url     : https://prove2.me/theorems/c48c03a4-727b-51a9-a31e-ee6d723b75d9
-- title:
--   Gram Schmidt Flag: mul elem apply
-- statement:
--   The Gram Schmidt Flag construction uses the mul elem apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean#L56-L58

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

theorem GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.mul_elem_apply (k : Fin N) (w : Fin N → ℂ) (B : Matrix (Fin N) (Fin N) ℂ) (i m : Fin N) :
    (B * elem k w) i m = B i m + B i k * w m := by sorry
