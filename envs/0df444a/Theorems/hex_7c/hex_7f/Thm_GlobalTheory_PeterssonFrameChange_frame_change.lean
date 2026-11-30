-- Prove2me | Theorems.hex_7c.hex_7f.Thm_GlobalTheory_PeterssonFrameChange_frame_change
-- name    : GlobalTheory.PeterssonFrameChange.frame_change
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:53:02.452238+00:00
-- url     : https://prove2.me/theorems/7c7f6f97-fcfe-443e-9a4b-c7cee88778f4
-- title:
--   Petersson Frame Change: frame change
-- statement:
--   The Petersson Frame Change construction uses the frame change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsMeasurePreservingFrameChangeProportionalHe.lean#L113-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsMeasurePreservingFrameChangeProportionalHe.lean#L113-L248

import Mathlib
import Definitions.hex_aa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProbabilityMeasureAutQuotientNormalized
import Definitions.hex_2f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMeasurePreservingFrameChangeProportionalHe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PeterssonFrameChange
open MeasureTheory Topology Matrix NumberField ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume
open scoped ENNReal
variable {r : ℕ}
set_option autoImplicit false
open MeasureTheory Topology Matrix NumberField
open scoped ENNReal
variable {r : ℕ}

theorem GlobalTheory.PeterssonFrameChange.frame_change : ∀ (E : Type) [Field E]
    [NumberField E] [IsCMField E] (r : ℕ) (X X' : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) (y : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r)
    (y' : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X'.Ψ r), X.Ψ = X'.Ψ → X.p0 = X'.p0 → y ∈ _root_.GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume.OrthFr X →
    y' ∈ _root_.GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume.OrthFr X' →
    (∀ (τ : X.Ψ), ∃ t : ℝ, t ≠ 0 ∧ X'.Gm.map τ.1 = (t : ℂ) • X.Gm.map τ.1) →
    ∃ (e : _root_.GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume.RealGrp X ≃ᵐ _root_.GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume.RealGrp X')
      (α : _root_.GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume.RealGrp X → _root_.GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume.RealGrp X)
      (u : _root_.GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume.RealGrp X),
      MeasurePreserving e (_root_.GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume.haarR X) (_root_.GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume.haarR X') ∧
      Measurable α ∧ (∀ t, α (α t) = u⁻¹ * t * u) ∧
      ∀ t (τ : X.Ψ) (τ' : X'.Ψ), τ.1 = τ'.1 →
        _root_.ReciprocityTheory.ChartRestriction.G.FD.mat y' τ' * ((e (α t) τ' : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) *
            (_root_.ReciprocityTheory.ChartRestriction.G.FD.mat y' τ')⁻¹ =
          _root_.ReciprocityTheory.ChartRestriction.G.FD.mat y τ * ((t τ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) * (_root_.ReciprocityTheory.ChartRestriction.G.FD.mat y τ)⁻¹ := by sorry
