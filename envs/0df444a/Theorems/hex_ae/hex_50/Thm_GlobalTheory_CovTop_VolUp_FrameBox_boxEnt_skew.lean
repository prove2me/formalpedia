-- Prove2me | Theorems.hex_ae.hex_50.Thm_GlobalTheory_CovTop_VolUp_FrameBox_boxEnt_skew
-- name    : GlobalTheory.CovTop.VolUp.FrameBox.boxEnt_skew
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-11T06:22:08.821321+00:00
-- url     : https://prove2.me/theorems/ae50a2d0-c454-56d3-adab-cd632216887d
-- title:
--   Frame Box: box Ent skew
-- statement:
--   The Frame Box construction uses the box Ent skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewHermitianBasisVectorTraceFreeSkewCond.lean#L29-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewHermitianBasisVectorTraceFreeSkewCond.lean#L29-L70

import Mathlib
import Definitions.hex_b4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfIsIdent
import Definitions.hex_ee.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianBasisVectorTraceFreeSkewCond
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.CovTop.VolUp.FrameBox.boxEnt_skew {r : ℕ} (d : Fin r → ℝ) (hd : ∀ a, d a = 1 ∨ d a = -1) (z a b a' b' : Fin r) :
    boxEnt d z a b b' a' * (d b' : ℂ) + (d a' : ℂ) * (starRingEnd ℂ) (boxEnt d z a b a' b') = 0 := by sorry
