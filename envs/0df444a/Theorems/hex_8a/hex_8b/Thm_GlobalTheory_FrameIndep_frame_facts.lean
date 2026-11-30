-- Prove2me | Theorems.hex_8a.hex_8b.Thm_GlobalTheory_FrameIndep_frame_facts
-- name    : GlobalTheory.FrameIndep.frame_facts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:22:30.782117+00:00
-- url     : https://prove2.me/theorems/8a8b5ca3-8a61-57da-bd90-78b4ebd68afb
-- title:
--   Frame Indep: frame facts
-- statement:
--   The Frame Indep construction uses the frame facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianHaarIndependentOfOrthonormalFrame.lean#L91-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianHaarIndependentOfOrthonormalFrame.lean#L91-L108

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarIndependentOfOrthonormalFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameIndep
open NumberField MeasureTheory Matrix GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
open scoped InnerProductSpace ComplexConjugate

theorem GlobalTheory.FrameIndep.frame_facts {E : Type} [Field E] {r p : ℕ} (τ : E →+* ℂ) (G : Matrix (Fin r) (Fin r) E)
    (M : Matrix (Fin r) (Fin r) ℂ) (h : gram τ G M = sgnMat r p) :
    M * M⁻¹ = 1 ∧ M⁻¹ * M = 1 ∧ (M⁻¹)ᵀ * sgnMat r p * cj (M⁻¹) = G.map τ := by sorry
