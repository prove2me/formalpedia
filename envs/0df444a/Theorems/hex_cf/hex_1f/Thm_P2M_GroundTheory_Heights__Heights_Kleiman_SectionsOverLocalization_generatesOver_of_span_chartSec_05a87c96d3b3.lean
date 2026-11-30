-- Prove2me | Theorems.hex_cf.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_generatesOver_of_span_chartSec_05a87c96d3b3
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_generatesOver_of_span_chartSec_05a87c96d3b3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:33:29.162875+00:00
-- url     : https://prove2.me/theorems/cf1fc115-c030-546f-87e7-04dac3014cf4
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization generates Over of span chart Sec 05a87c96d3b3: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization generates O
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization generates Over of span chart Sec 05a87c96d3b3 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization generates Over of span chart Sec 05a87c96d3b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PChartSecGen.lean#L213-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PChartSecGen.lean#L213-L335

import Mathlib
import Definitions.hex_2c.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PBundlePair
import Definitions.hex_ba.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockBase
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_b8.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PChartSecGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
noncomputable section
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra S Ω]
  {y : (Σ k, ι k) → Ω} {k₀ : K} {N : ℕ} {e : ι k₀ ≃ Fin (N + 1)}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_generatesOver_of_span_chartSec_05a87c96d3b3 (hy : IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase S y k₀) (β : K → ℤ) {n : ℕ}
    (η : Fin n → Ω) (hη : ∀ j, η j ∈ secOver S y β)
    (hspan : ∀ I : Kleiman.Chart (baseVec y k₀ e),
      (Submodule.span (Kleiman.chartRing S (baseVec y k₀ e) I) (Set.range η) : Set Ω) =
        chartSecOver S y k₀ e β I) :
    GeneratesOver S y β η := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«generatesOver_of_span_chartSec» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_generatesOver_of_span_chartSec_05a87c96d3b3
