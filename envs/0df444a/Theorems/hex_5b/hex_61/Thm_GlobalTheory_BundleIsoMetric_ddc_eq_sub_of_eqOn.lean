-- Prove2me | Theorems.hex_5b.hex_61.Thm_GlobalTheory_BundleIsoMetric_ddc_eq_sub_of_eqOn
-- name    : GlobalTheory.BundleIsoMetric.ddc_eq_sub_of_eqOn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:21:11.666115+00:00
-- url     : https://prove2.me/theorems/5b617c0a-b287-4a17-9785-4ebf2f55ac3b
-- title:
--   Bundle Iso Metric: ddc eq sub of eq On
-- statement:
--   The Bundle Iso Metric construction uses the ddc eq sub of eq On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricBundleIsomorphismFlat.lean#L15-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricBundleIsomorphismFlat.lean#L15-L41

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_83.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqHolomorphicDdcZeroStatement
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_c1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricBundleIsomorphismFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.BundleIsoMetric
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem GlobalTheory.BundleIsoMetric.ddc_eq_sub_of_eqOn {U : Set (Pt E g)} (hU : IsOpen U) {u u₁ u₂ : Pt E g → ℝ}
    (h₁ : ContDiffOn ℝ ∞ u₁ U) (h₂ : ContDiffOn ℝ ∞ u₂ U)
    (hu : ∀ Q ∈ U, u Q = u₁ Q - u₂ Q) {P : Pt E g} (hP : P ∈ U) (v w : Pt E g) :
    ddc u P v w = ddc u₁ P v w - ddc u₂ P v w := by sorry
