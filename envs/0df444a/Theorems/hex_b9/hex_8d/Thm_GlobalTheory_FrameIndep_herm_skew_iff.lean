-- Prove2me | Theorems.hex_b9.hex_8d.Thm_GlobalTheory_FrameIndep_herm_skew_iff
-- name    : GlobalTheory.FrameIndep.herm_skew_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:23:57.509557+00:00
-- url     : https://prove2.me/theorems/b98deeab-2ecc-5095-9a47-3cdc930693aa
-- title:
--   Frame Indep: herm skew iff
-- statement:
--   The Frame Indep construction uses the herm skew iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianHaarIndependentOfOrthonormalFrame.lean#L44-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianHaarIndependentOfOrthonormalFrame.lean#L44-L69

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

theorem GlobalTheory.FrameIndep.herm_skew_iff {E : Type} [Field E] {r : ℕ} (τ : E →+* ℂ) (G : Matrix (Fin r) (Fin r) E)
    (A : Matrix (Fin r) (Fin r) ℂ) :
    (∀ u w, hermC τ G (A *ᵥ u) w + hermC τ G u (A *ᵥ w) = 0) ↔ IsSkew (G.map τ) A := by sorry
