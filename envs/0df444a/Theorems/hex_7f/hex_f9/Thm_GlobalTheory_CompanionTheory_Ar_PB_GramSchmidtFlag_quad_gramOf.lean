-- Prove2me | Theorems.hex_7f.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_quad_gramOf
-- name    : GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.quad_gramOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:17:00.112411+00:00
-- url     : https://prove2.me/theorems/7ff9dd78-c5b6-4b83-b3b5-edac3915e96c
-- title:
--   Gram Schmidt Flag: quad gram Of
-- statement:
--   The Gram Schmidt Flag construction uses the quad gram Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean#L25-L30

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

theorem GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.quad_gramOf (d : Fin N → ℝ) (g : Matrix (Fin N) (Fin N) ℂ) (y : Fin N → ℂ) :
    star y ⬝ᵥ (gramOf d g *ᵥ y) =
      star (g *ᵥ y) ⬝ᵥ (diagonal (fun i => (d i : ℂ)) *ᵥ (g *ᵥ y)) := by sorry
