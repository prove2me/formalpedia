-- Prove2me | Theorems.hex_b6.hex_cd.Thm_GlobalTheory_ThetaMetDdc_chernIsFlat_exp_quad
-- name    : GlobalTheory.ThetaMetDdc.chernIsFlat_exp_quad
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:09:10.724284+00:00
-- url     : https://prove2.me/theorems/b6cd6d0b-6dba-5f9f-9a0c-3d3629437f72
-- title:
--   Theta Met Ddc: chern Is Flat exp quad
-- statement:
--   The Theta Met Ddc construction uses the chern Is Flat exp quad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernFlatOfQuadraticDerivative.lean#L11-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernFlatOfQuadraticDerivative.lean#L11-L82

import Mathlib
import Definitions.hex_fd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReQuad
import Definitions.hex_a4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFlatOfQuadraticDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.ThetaMet
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.ThetaMetDdc

theorem GlobalTheory.ThetaMetDdc.chernIsFlat_exp_quad :
    ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Set E}
      {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ContDiffOn ℝ ∞ (flat τ) (cov B g) →
      ContDiffOn ℝ ∞ (quad τ) (cov B g) → ContDiffOn ℝ ∞ (reQuad τ) (cov B g) →
      (∀ P ∈ cov B g, ∀ v : Pt E g, fderiv ℝ (quad τ) P (Complex.I • v) =
        fderiv ℝ (reQuad τ) P v + 2 * ∑ i, flat τ P (Sum.inl i) * dflat τ P v (Sum.inr i)) →
      ChernIsFlat B τ (fun P => Real.exp (-2 * π * quad τ P)) := by sorry
