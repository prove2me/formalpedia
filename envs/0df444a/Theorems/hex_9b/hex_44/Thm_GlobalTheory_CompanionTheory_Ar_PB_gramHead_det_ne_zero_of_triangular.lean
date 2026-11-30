-- Prove2me | Theorems.hex_9b.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_PB_gramHead_det_ne_zero_of_triangular
-- name    : GlobalTheory.CompanionTheory.Ar.PB.gramHead_det_ne_zero_of_triangular
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:17:20.119181+00:00
-- url     : https://prove2.me/theorems/9b4483fd-47bb-4d0c-a304-043ecbd48770
-- title:
--   PB: gram Head det ne zero of triangular
-- statement:
--   The PB construction uses the gram Head det ne zero of triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GramLogUnitaryTriangularInvariance.lean#L120-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GramLogUnitaryTriangularInvariance.lean#L120-L134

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

theorem GlobalTheory.CompanionTheory.Ar.PB.gramHead_det_ne_zero_of_triangular {N : ℕ} (hd : Fin N → ℝ) (hd0 : ∀ a, hd a ≠ 0) (k : ℕ)
    (b : Matrix (Fin N) (Fin N) ℂ) (hb : b.BlockTriangular id) (hu : IsUnit b.det) :
    (gramHead hd k b).det ≠ 0 := by sorry
