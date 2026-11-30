-- Prove2me | Theorems.hex_ae.hex_1a.Thm_P2M_GlobalTheory_TorsionForm_Gauge_AdjConj_d10_smul__47eef06625bc
-- name    : P2M_GlobalTheory_TorsionForm_Gauge_AdjConj_d10_smul__47eef06625bc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:56:30.061303+00:00
-- url     : https://prove2.me/theorems/ae1a878b-8fc6-537f-abf3-11049201d8c2
-- title:
--   P2 M Global Theory Torsion Form Gauge Adj Conj d10 smul  47eef06625bc: P2 M Global Theory Torsion Form Gauge Adj Conj d10 smul  47eef06625bc
-- statement:
--   The P2 M Global Theory Torsion Form Gauge Adj Conj d10 smul  47eef06625bc construction uses the P2 M Global Theory Torsion Form Gauge Adj Conj d10 smul  47eef06625bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAdjointGaugeReframeCompat.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAdjointGaugeReframeCompat.lean#L31-L34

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

theorem P2M_GlobalTheory_TorsionForm_Gauge_AdjConj_d10_smul__47eef06625bc (f : Pt E g → ℂ) (P v : Pt E g) (z : ℂ) :
    d10 f P (z • v) = z • d10 f P v := by sorry

alias «GlobalTheory».«TorsionForm».«Gauge».«AdjConj».«d10_smul'» := P2M_GlobalTheory_TorsionForm_Gauge_AdjConj_d10_smul__47eef06625bc
