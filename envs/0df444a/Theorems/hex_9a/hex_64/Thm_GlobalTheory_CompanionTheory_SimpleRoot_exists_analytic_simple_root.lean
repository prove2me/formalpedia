-- Prove2me | Theorems.hex_9a.hex_64.Thm_GlobalTheory_CompanionTheory_SimpleRoot_exists_analytic_simple_root
-- name    : GlobalTheory.CompanionTheory.SimpleRoot.exists_analytic_simple_root
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:23:31.663058+00:00
-- url     : https://prove2.me/theorems/9a64f997-2049-4d29-a0c6-c9ce4fdaa632
-- title:
--   Simple Root: exists analytic simple root
-- statement:
--   The Simple Root construction uses the exists analytic simple root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ImplicitRootAnalytic.lean#L7-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ImplicitRootAnalytic.lean#L7-L50

import Mathlib
import Definitions.hex_4d.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ImplicitRootAnalytic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SimpleRoot

theorem GlobalTheory.CompanionTheory.SimpleRoot.exists_analytic_simple_root
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (n : ℕ)
    (c : ℕ → E → ℂ) (w₀ : E) (τ₀ : ℂ) (hc : ∀ j, AnalyticAt ℂ (c j) w₀)
    (h0 : ∑ j ∈ Finset.range (n + 1), c j w₀ * τ₀ ^ j = 0)
    (h1 : ∑ j ∈ Finset.range (n + 1), (j : ℂ) * c j w₀ * τ₀ ^ (j - 1) ≠ 0) :
    ∃ (V : Set E) (W : Set ℂ) (g : E → ℂ), IsOpen V ∧ w₀ ∈ V ∧ IsOpen W ∧ τ₀ ∈ W ∧
      AnalyticOnNhd ℂ g V ∧ ∀ w ∈ V, ∀ τ ∈ W,
        ∑ j ∈ Finset.range (n + 1), c j w * τ ^ j = 0 → τ = g w := by sorry
