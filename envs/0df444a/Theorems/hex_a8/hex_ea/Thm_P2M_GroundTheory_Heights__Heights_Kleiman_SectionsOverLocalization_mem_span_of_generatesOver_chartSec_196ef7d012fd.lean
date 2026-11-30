-- Prove2me | Theorems.hex_a8.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_span_of_generatesOver_chartSec_196ef7d012fd
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_span_of_generatesOver_chartSec_196ef7d012fd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:36:57.06792+00:00
-- url     : https://prove2.me/theorems/a8eabab4-ae3f-5bc1-b43b-a2ef430e832c
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem span of generates Over chart Sec 196ef7d012fd: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem spa
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem span of generates Over chart Sec 196ef7d012fd construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem span of generates Over chart Sec 196ef7d012fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PChartSecGen.lean#L138-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PChartSecGen.lean#L138-L211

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_span_of_generatesOver_chartSec_196ef7d012fd (hy : IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase S y k₀) (β : K → ℤ) {n : ℕ}
    (η : Fin n → Ω) (hgen : GeneratesOver S y β η) (I : Kleiman.Chart (baseVec y k₀ e)) (t : Ω)
    (ht : t ∈ chartSecOver S y k₀ e β I) :
    t ∈ Submodule.span (Kleiman.chartRing S (baseVec y k₀ e) I) (Set.range η) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mem_span_of_generatesOver_chartSec» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_span_of_generatesOver_chartSec_196ef7d012fd
