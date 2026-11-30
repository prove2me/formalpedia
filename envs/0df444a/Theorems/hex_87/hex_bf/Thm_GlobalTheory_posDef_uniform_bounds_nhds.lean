-- Prove2me | Theorems.hex_87.hex_bf.Thm_GlobalTheory_posDef_uniform_bounds_nhds
-- name    : GlobalTheory.posDef_uniform_bounds_nhds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:34:31.785404+00:00
-- url     : https://prove2.me/theorems/87bf45c7-a749-4024-b768-a2d14717320c
-- title:
--   Global Theory: pos Def uniform bounds nhds
-- statement:
--   The Global Theory construction uses the pos Def uniform bounds nhds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PosDefUniformBoundsNearPoint.lean#L74-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PosDefUniformBoundsNearPoint.lean#L74-L117

import Mathlib
import Definitions.hex_cb.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefUniformBoundsNearPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Topology ComplexOrder
open GlobalTheory

theorem GlobalTheory.posDef_uniform_bounds_nhds : ∀ (Y : Type) [TopologicalSpace Y] (n : Type) [Fintype n]
    (K : Y → Matrix n n ℂ) (y₀ : Y), ContinuousAt K y₀ → (K y₀).PosDef →
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ᶠ y in 𝓝 y₀, ∀ u : n → ℂ,
      c * ‖u‖ ^ 2 ≤ (star u ⬝ᵥ K y *ᵥ u).re ∧ (star u ⬝ᵥ K y *ᵥ u).re ≤ C * ‖u‖ ^ 2 := by sorry
