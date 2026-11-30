-- Prove2me | Theorems.hex_c4.hex_6f.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_elem_conj_mul_apply
-- name    : GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.elem_conj_mul_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:10:20.515341+00:00
-- url     : https://prove2.me/theorems/c46f3a86-9eb8-4fd4-99b3-0b2d5f9bb7a6
-- title:
--   Gram Schmidt Flag: elem conj mul apply
-- statement:
--   The Gram Schmidt Flag construction uses the elem conj mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean#L60-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean#L60-L68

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

theorem GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.elem_conj_mul_apply (k : Fin N) (w : Fin N → ℂ) (B : Matrix (Fin N) (Fin N) ℂ)
    (i m : Fin N) : ((elem k w)ᴴ * B) i m = B i m + star (w i) * B k m := by sorry
