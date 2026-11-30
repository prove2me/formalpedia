-- Prove2me | Theorems.hex_c6.hex_ea.Thm_GlobalTheory_NormCubical_ddc_sub
-- name    : GlobalTheory.NormCubical.ddc_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:19:29.344525+00:00
-- url     : https://prove2.me/theorems/c6ea8dd4-a731-4c14-8e19-8342523da578
-- title:
--   Norm Cubical: ddc sub
-- statement:
--   The Norm Cubical construction uses the ddc sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CubicalMetricOfFlatMetric.lean#L28-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CubicalMetricOfFlatMetric.lean#L28-L43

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

theorem GlobalTheory.NormCubical.ddc_sub {u₁ u₂ : Pt E g → ℝ} {P : Pt E g} (h₁ : ContDiffAt ℝ 2 u₁ P)
    (h₂ : ContDiffAt ℝ 2 u₂ P) (v w : Pt E g) :
    ddc (fun Q => u₁ Q - u₂ Q) P v w = ddc u₁ P v w - ddc u₂ P v w := by sorry
