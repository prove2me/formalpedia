-- Prove2me | Theorems.hex_c9.hex_48.Thm_GlobalTheory_SuperconnSmooth_main
-- name    : GlobalTheory.SuperconnSmooth.main
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:49:40.93075+00:00
-- url     : https://prove2.me/theorems/c94865d1-734e-4d1f-ad52-d0728ce50770
-- title:
--   Superconn Smooth: main
-- statement:
--   The Superconn Smooth construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnSuperconn.lean#L163-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnSuperconn.lean#L163-L168

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_c8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconn
import Theorems.hex_f1.hex_8c.Thm_GlobalTheory_FlatSmooth_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
noncomputable section

theorem GlobalTheory.SuperconnSmooth.main : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
    [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ →
    ∀ {h : Pt E g → ℝ}, ContDiffOn ℝ ∞ h (cov B g) → (∀ P ∈ cov B g, 0 < h P) →
    ∀ (β : Fin n → E) (u : ℝ) {σ : Pt E g → Ext (n + n + g)}, ContDiffOn ℝ ∞ σ (cov B g) →
    ContDiffOn ℝ ∞ (superconn τ h β u σ) (cov B g) := by sorry
