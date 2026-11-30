-- Prove2me | Theorems.hex_d3.hex_b7.Thm_GlobalTheory_ClosableSchur_tendsto_zero_of_norm_sq
-- name    : GlobalTheory.ClosableSchur.tendsto_zero_of_norm_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:57:21.249469+00:00
-- url     : https://prove2.me/theorems/d3b77977-e57f-570e-90d2-cf6a08ec4e5a
-- title:
--   Closable Schur: tendsto zero of norm sq
-- statement:
--   The Closable Schur construction uses the tendsto zero of norm sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SchurInnerEqPairClosableNormInvariant.lean#L25-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SchurInnerEqPairClosableNormInvariant.lean#L25-L35

import Mathlib
import Definitions.hex_12.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerOfNormEq
import Definitions.hex_20.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurInnerEqPairClosableNormInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.ClosableSchur

theorem GlobalTheory.ClosableSchur.tendsto_zero_of_norm_sq {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (D : Submodule ℂ H) (A : H →ₗ[ℂ] E) (a : ℝ)
    (h : ∀ w ∈ D, ‖A w‖ ^ 2 = a * ‖w‖ ^ 2) (u : ℕ → H) (hu : ∀ i, u i ∈ D)
    (h0 : Tendsto u atTop (𝓝 0)) : Tendsto (fun i => A (u i)) atTop (𝓝 0) := by sorry
