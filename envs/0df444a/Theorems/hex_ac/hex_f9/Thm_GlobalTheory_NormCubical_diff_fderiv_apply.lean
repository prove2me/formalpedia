-- Prove2me | Theorems.hex_ac.hex_f9.Thm_GlobalTheory_NormCubical_diff_fderiv_apply
-- name    : GlobalTheory.NormCubical.diff_fderiv_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:19:15.096474+00:00
-- url     : https://prove2.me/theorems/acf9ef2d-fd3d-5469-9c5d-57b1bae2e7b3
-- title:
--   Norm Cubical: diff fderiv apply
-- statement:
--   The Norm Cubical construction uses the diff fderiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CubicalMetricOfFlatMetric.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CubicalMetricOfFlatMetric.lean#L23-L26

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

theorem GlobalTheory.NormCubical.diff_fderiv_apply {u : Pt E g → ℝ} {P : Pt E g} (hu : ContDiffAt ℝ 2 u P) (a : Pt E g) :
    DifferentiableAt ℝ (fun Q => fderiv ℝ u Q a) P := by sorry
