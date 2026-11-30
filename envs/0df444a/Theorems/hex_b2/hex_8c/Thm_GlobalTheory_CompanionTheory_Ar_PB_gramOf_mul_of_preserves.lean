-- Prove2me | Theorems.hex_b2.hex_8c.Thm_GlobalTheory_CompanionTheory_Ar_PB_gramOf_mul_of_preserves
-- name    : GlobalTheory.CompanionTheory.Ar.PB.gramOf_mul_of_preserves
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:16:51.83232+00:00
-- url     : https://prove2.me/theorems/b28c4d72-15b6-4e23-97b5-879029eac809
-- title:
--   PB: gram Of mul of preserves
-- statement:
--   The PB construction uses the gram Of mul of preserves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GramLogUnitaryTriangularInvariance.lean#L86-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GramLogUnitaryTriangularInvariance.lean#L86-L94

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_07.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsOpenFlagDomainNondegenerateMinorsStatement
import Definitions.hex_cb.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramLogUnitaryTriangularInvariance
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
open Matrix Topology
open scoped ComplexOrder

theorem GlobalTheory.CompanionTheory.Ar.PB.gramOf_mul_of_preserves {N : ℕ} (hd : Fin N → ℝ) (u g : Matrix (Fin N) (Fin N) ℂ)
    (hu : gramOf hd u = diagonal (fun i => ((hd i : ℝ) : ℂ))) :
    gramOf hd (u * g) = gramOf hd g := by sorry
