-- Prove2me | Theorems.hex_5c.hex_ec.Thm_GlobalTheory_TorsionForm_Gauge_AdjConj_d10_sum_smul_vert
-- name    : GlobalTheory.TorsionForm.Gauge.AdjConj.d10_sum_smul_vert
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:56:35.823159+00:00
-- url     : https://prove2.me/theorems/5cecf4c0-a4d2-5c93-a9d5-10d7d547ef32
-- title:
--   Adj Conj: d10 sum smul vert
-- statement:
--   The Adj Conj construction uses the d10 sum smul vert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAdjointGaugeReframeCompat.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAdjointGaugeReframeCompat.lean#L54-L56

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_9b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapContractionStatement
import Definitions.hex_3d.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnFrameAtStatement
import Definitions.hex_87.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReframeVerticalDerivativeStatement
import Definitions.hex_2f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoebImaginaryPartTransformStatement
import Definitions.hex_69.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnitStatement
import Definitions.hex_82.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAdjointGaugeReframeCompat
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
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge GlobalTheory.TorsionForm.Gauge.AdjConj
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}

theorem GlobalTheory.TorsionForm.Gauge.AdjConj.d10_sum_smul_vert (f : Pt E g → ℂ) (P : Pt E g) (x : Fin g → ℂ) :
    d10 f P (∑ c, x c • vert E c) = ∑ c, x c • d10 f P (vert E c) := by sorry
