-- Prove2me | Theorems.hex_92.hex_5c.Thm_GlobalTheory_CovTop_VolUp_FrameBox_norm_boxVec
-- name    : GlobalTheory.CovTop.VolUp.FrameBox.norm_boxVec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-11T06:16:13.536151+00:00
-- url     : https://prove2.me/theorems/925cde67-8c0f-5f63-9ef9-2d62eef1cbda
-- title:
--   Frame Box: norm box Vec
-- statement:
--   The Frame Box construction uses the norm box Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormSkewHermitianBasisVectorEqSqrtTwo.lean#L33-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormSkewHermitianBasisVectorEqSqrtTwo.lean#L33-L51

import Mathlib
import Definitions.hex_b4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfIsIdent
import Definitions.hex_3a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSkewHermitianBasisVectorEqSqrtTwo
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CovTop.VolUp GlobalTheory.CovTop.VolUp.FrameBox
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.VolUp GlobalTheory.CovTop.VolUp.FrameBox

theorem GlobalTheory.CovTop.VolUp.FrameBox.norm_boxVec : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (Ψ : Finset (E →+* ℂ)) (d : Ψ → Fin r → ℝ) (z : Fin r), (∀ τ a, d τ a = 1 ∨ d τ a = -1) → ∀ k, ‖boxVec d z k‖ = √2 := by sorry
