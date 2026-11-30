-- Prove2me | Theorems.hex_5d.hex_e3.Thm_P2M_GlobalTheory_TorsionForm_Gauge_AdjConj_d10_finset_sum__93b3aa34395c
-- name    : P2M_GlobalTheory_TorsionForm_Gauge_AdjConj_d10_finset_sum__93b3aa34395c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:57:45.92268+00:00
-- url     : https://prove2.me/theorems/5de3256b-273d-4afd-831f-be56c7bae8dd
-- title:
--   P2 M Global Theory Torsion Form Gauge Adj Conj d10 finset sum  93b3aa34395c: P2 M Global Theory Torsion Form Gauge Adj Conj d10 finset sum  93b3aa34395c
-- statement:
--   The P2 M Global Theory Torsion Form Gauge Adj Conj d10 finset sum  93b3aa34395c construction uses the P2 M Global Theory Torsion Form Gauge Adj Conj d10 finset sum  93b3aa34395c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAdjointGaugeReframeCompat.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAdjointGaugeReframeCompat.lean#L50-L52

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

theorem P2M_GlobalTheory_TorsionForm_Gauge_AdjConj_d10_finset_sum__93b3aa34395c {m : ℕ} (f : Pt E g → Ext m) (P : Pt E g) (x : Fin g → ℂ) :
    d10 f P (∑ c, x c • vert E c) = ∑ c, x c • d10 f P (vert E c) := by sorry

alias «GlobalTheory».«TorsionForm».«Gauge».«AdjConj».«d10_finset_sum'» := P2M_GlobalTheory_TorsionForm_Gauge_AdjConj_d10_finset_sum__93b3aa34395c
