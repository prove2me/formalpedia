-- Prove2me | Theorems.hex_7d.hex_05.Thm_GlobalTheory_FrameIndep_trace_conj_mul
-- name    : GlobalTheory.FrameIndep.trace_conj_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:23:40.761421+00:00
-- url     : https://prove2.me/theorems/7d05c81d-a145-56d5-ae11-702c57e4ea77
-- title:
--   Frame Indep: trace conj mul
-- statement:
--   The Frame Indep construction uses the trace conj mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianHaarIndependentOfOrthonormalFrame.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianHaarIndependentOfOrthonormalFrame.lean#L37-L42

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

theorem GlobalTheory.FrameIndep.trace_conj_mul {r : ℕ} {k l Y Z : Matrix (Fin r) (Fin r) ℂ} (hlk : l * k = 1) :
    ((k * Y * l) * (k * Z * l)).trace = (Y * Z).trace := by sorry
