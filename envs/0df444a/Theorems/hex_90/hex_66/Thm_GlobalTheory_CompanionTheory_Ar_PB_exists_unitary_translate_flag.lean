-- Prove2me | Theorems.hex_90.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_PB_exists_unitary_translate_flag
-- name    : GlobalTheory.CompanionTheory.Ar.PB.exists_unitary_translate_flag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:10:52.99768+00:00
-- url     : https://prove2.me/theorems/90665dc8-4760-4759-9d6e-6523e96f293c
-- title:
--   PB: exists unitary translate flag
-- statement:
--   The PB construction uses the exists unitary translate flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean#L353-L376
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean#L353-L376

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

theorem GlobalTheory.CompanionTheory.Ar.PB.exists_unitary_translate_flag :
    ∀ (N j : ℕ), j ≤ N → ∀ g : Matrix (Fin N) (Fin N) ℂ, InFlagDomain N j g →
      ∃ u b : Matrix (Fin N) (Fin N) ℂ,
        gramOf (sigForm N j) u = diagonal (fun i => ((sigForm N j i : ℝ) : ℂ)) ∧
        b.BlockTriangular id ∧ IsUnit b.det ∧ u * g = b := by sorry
