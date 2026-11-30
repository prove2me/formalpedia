-- Prove2me | Theorems.hex_8f.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_single_quad
-- name    : GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.single_quad
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:10:27.249676+00:00
-- url     : https://prove2.me/theorems/8f7d72d4-e974-43d2-8e73-655529f5ab75
-- title:
--   Gram Schmidt Flag: single quad
-- statement:
--   The Gram Schmidt Flag construction uses the single quad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean#L39-L44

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

theorem GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.single_quad (B : Matrix (Fin N) (Fin N) ℂ) (k : Fin N) :
    star (Pi.single k (1 : ℂ) : Fin N → ℂ) ⬝ᵥ (B *ᵥ Pi.single k 1) = B k k := by sorry
