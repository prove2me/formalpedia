-- Prove2me | Theorems.hex_61.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_gramOf_mul
-- name    : GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.gramOf_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:17:31.695831+00:00
-- url     : https://prove2.me/theorems/614bbf09-b763-433d-826e-c03252fa5841
-- title:
--   Gram Schmidt Flag: gram Of mul
-- statement:
--   The Gram Schmidt Flag construction uses the gram Of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean#L21-L23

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

theorem GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.gramOf_mul (d : Fin N → ℝ) (g c : Matrix (Fin N) (Fin N) ℂ) :
    gramOf d (g * c) = cᴴ * gramOf d g * c := by sorry
