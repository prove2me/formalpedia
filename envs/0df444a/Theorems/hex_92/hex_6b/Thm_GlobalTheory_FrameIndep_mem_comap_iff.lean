-- Prove2me | Theorems.hex_92.hex_6b.Thm_GlobalTheory_FrameIndep_mem_comap_iff
-- name    : GlobalTheory.FrameIndep.mem_comap_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:23:58.423508+00:00
-- url     : https://prove2.me/theorems/926b76de-b77f-56b3-ab9c-feafaed6c5aa
-- title:
--   Frame Indep: mem comap iff
-- statement:
--   The Frame Indep construction uses the mem comap iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianHaarIndependentOfOrthonormalFrame.lean#L170-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianHaarIndependentOfOrthonormalFrame.lean#L170-L187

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

theorem GlobalTheory.FrameIndep.mem_comap_iff {E : Type} [Field E] [NumberField E] [IsCMField E] {r p : ℕ} {Ψ : Finset (E →+* ℂ)}
    (G : Matrix (Fin r) (Fin r) E) (x : Frame Ψ r) (hx : ∀ τ : Ψ, gram τ.1 G (mat x τ) = sgnMat r p)
    (Y : WW Ψ r) :
    Y ∈ (realLie Ψ G).comap (fromFrame x) ↔ ∀ τ : Ψ, (blk Y τ).trace = 0 ∧ IsSkew (sgnMat r p) (blk Y τ) := by sorry
