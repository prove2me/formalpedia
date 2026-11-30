-- Prove2me | Theorems.hex_c0.hex_4c.Thm_GlobalTheory_T_implicit_root_analytic
-- name    : GlobalTheory.T.implicit_root_analytic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:28:22.607403+00:00
-- url     : https://prove2.me/theorems/c04c6f42-8e67-434a-bd44-ff9a69549269
-- title:
--   T: implicit root analytic
-- statement:
--   The T construction uses the implicit root analytic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ImplicitRootAnalyticStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ImplicitRootAnalyticStatement.lean#L5-L6

import Mathlib
import Definitions.hex_4d.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ImplicitRootAnalytic
import Mathlib
import Definitions.hex_db.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ImplicitRootAnalyticStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.implicit_root_analytic : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (n : ℕ) (c : ℕ → E → ℂ) (w₀ : E) (τ₀ : ℂ), (∀ j, AnalyticAt ℂ (c j) w₀) → ∑ j ∈ Finset.range (n + 1), c j w₀ * τ₀ ^ j = 0 → ∑ j ∈ Finset.range (n + 1), (j : ℂ) * c j w₀ * τ₀ ^ (j - 1) ≠ 0 → ∃ (V : Set E) (W : Set ℂ) (g : E → ℂ), IsOpen V ∧ w₀ ∈ V ∧ IsOpen W ∧ τ₀ ∈ W ∧ AnalyticOnNhd ℂ g V ∧ ∀ w ∈ V, ∀ τ ∈ W, ∑ j ∈ Finset.range (n + 1), c j w * τ ^ j = 0 → τ = g w := by sorry
