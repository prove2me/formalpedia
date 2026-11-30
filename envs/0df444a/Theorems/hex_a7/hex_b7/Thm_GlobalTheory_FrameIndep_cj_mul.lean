-- Prove2me | Theorems.hex_a7.hex_b7.Thm_GlobalTheory_FrameIndep_cj_mul
-- name    : GlobalTheory.FrameIndep.cj_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:22:28.932261+00:00
-- url     : https://prove2.me/theorems/a7b75104-4d3c-5d42-848c-2375528a5181
-- title:
--   Frame Indep: cj mul
-- statement:
--   The Frame Indep construction uses the cj mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianHaarIndependentOfOrthonormalFrame.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianHaarIndependentOfOrthonormalFrame.lean#L13-L14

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

theorem GlobalTheory.FrameIndep.cj_mul {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℂ) : cj (A * B) = cj A * cj B := by sorry
