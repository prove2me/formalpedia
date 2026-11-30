-- Prove2me | Theorems.hex_93.hex_8e.Thm_GlobalTheory_CompanionTheory_GramCompact_form_smul
-- name    : GlobalTheory.CompanionTheory.GramCompact.form_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:20:33.072848+00:00
-- url     : https://prove2.me/theorems/938e4da9-ae55-45cc-b6bf-83f3437a2b60
-- title:
--   Gram Compact: form smul
-- statement:
--   The Gram Compact construction uses the form smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsCompactSphere.lean#L53-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsCompactSphere.lean#L53-L61

import Mathlib
import Definitions.hex_09.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsCompactSphere
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped BigOperators ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GramCompact

theorem GlobalTheory.CompanionTheory.GramCompact.form_smul {m : Type} [Fintype m] (A : Matrix m m ℂ) (r : ℝ) (w : m → ℂ) :
    (star ((r : ℂ) • w) ⬝ᵥ (A *ᵥ ((r : ℂ) • w))).re = r ^ 2 * (star w ⬝ᵥ (A *ᵥ w)).re := by sorry
