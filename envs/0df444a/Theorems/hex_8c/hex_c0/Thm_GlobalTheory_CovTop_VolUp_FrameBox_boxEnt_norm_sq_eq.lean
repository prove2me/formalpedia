-- Prove2me | Theorems.hex_8c.hex_c0.Thm_GlobalTheory_CovTop_VolUp_FrameBox_boxEnt_norm_sq_eq
-- name    : GlobalTheory.CovTop.VolUp.FrameBox.boxEnt_norm_sq_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-11T06:22:40.706531+00:00
-- url     : https://prove2.me/theorems/8cc0d0ab-e3cc-5a50-b6b8-a8897f3c5ab4
-- title:
--   Frame Box: box Ent norm sq eq
-- statement:
--   The Frame Box construction uses the box Ent norm sq eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormSkewHermitianBasisVectorEqSqrtTwo.lean#L7-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormSkewHermitianBasisVectorEqSqrtTwo.lean#L7-L31

import Mathlib
import Definitions.hex_b4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfIsIdent
import Definitions.hex_3a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSkewHermitianBasisVectorEqSqrtTwo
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

theorem GlobalTheory.CovTop.VolUp.FrameBox.boxEnt_norm_sq_eq {r : ℕ} (d : Fin r → ℝ) (hd : ∀ a, d a = 1 ∨ d a = -1) (z a b : Fin r)
    (hab : (a, b) ≠ (z, z)) :
    ∃ P Q : Fin r × Fin r, P ≠ Q ∧ ∀ p : Fin r × Fin r,
      ‖boxEnt d z a b p.1 p.2‖ ^ 2 = (if p = P then 1 else 0) + (if p = Q then 1 else 0) := by sorry
