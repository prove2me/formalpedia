-- Prove2me | Theorems.hex_8e.hex_45.Thm_GlobalTheory_CompanionTheory_ExpChart_DualElements_exists_det_ne_zero
-- name    : GlobalTheory.CompanionTheory.ExpChart.DualElements.exists_det_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:19:19.353254+00:00
-- url     : https://prove2.me/theorems/8e458b2f-8963-44b8-aa37-346a59db026b
-- title:
--   Dual Elements: exists det ne zero
-- statement:
--   The Dual Elements construction uses the exists det ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsDualElements.lean#L6-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsDualElements.lean#L6-L41

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDualElements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ExpChart GlobalTheory.CompanionTheory.ExpChart.DualElements

theorem GlobalTheory.CompanionTheory.ExpChart.DualElements.exists_det_ne_zero {X : Type} {g : ℕ} (w : X → Fin g → ℂ)
    (h : ∀ c : Fin g → ℂ, (∀ x, ∑ a, c a * w x a = 0) → c = 0) :
    ∃ a : Fin g → X, (Matrix.of fun i j => w (a i) j).det ≠ 0 := by sorry
