-- Prove2me | Theorems.hex_9e.hex_b3.Thm_GlobalTheory_NormCubical_ddc_comp_clm
-- name    : GlobalTheory.NormCubical.ddc_comp_clm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:18:37.486747+00:00
-- url     : https://prove2.me/theorems/9eb39c54-35cf-4ceb-b3a0-938a61e10964
-- title:
--   Norm Cubical: ddc comp clm
-- statement:
--   The Norm Cubical construction uses the ddc comp clm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CubicalMetricOfFlatMetric.lean#L45-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CubicalMetricOfFlatMetric.lean#L45-L68

import Mathlib
import Definitions.hex_d1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormMulPullZeroSectionStatement
import Definitions.hex_83.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqHolomorphicDdcZeroStatement
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_0a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalMetricOfFlatMetric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.NormCubical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}

theorem GlobalTheory.NormCubical.ddc_comp_clm (L : Pt E g →L[ℂ] Pt E g) {u : Pt E g → ℝ} {P : Pt E g}
    (hu : ContDiffAt ℝ 2 u (L P)) (v w : Pt E g) :
    ddc (fun Q => u (L Q)) P v w = ddc u (L P) (L v) (L w) := by sorry
