-- Prove2me | Theorems.hex_c8.hex_51.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_baseRatio_mem_71e489582af0
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_baseRatio_mem_71e489582af0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:32:39.606484+00:00
-- url     : https://prove2.me/theorems/c851b100-be41-5fde-b616-efb3a1126cf4
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization base Ratio mem 71e489582af0: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization base Ratio mem 71e489582af0
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization base Ratio mem 71e489582af0 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization base Ratio mem 71e489582af0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PChartSecMul.lean#L39-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PChartSecMul.lean#L39-L46

import Mathlib
import Definitions.hex_47.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerAlt
import Definitions.hex_2c.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PBundlePair
import Definitions.hex_f5.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PChartSecMul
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
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]
  [Algebra S Ω]
omit [Fintype K] [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_baseRatio_mem_71e489582af0 (y : (Σ k, ι k) → Ω) (k₀ : K) {N : ℕ} {e : ι k₀ ≃ Fin (N + 1)}
    (I : Kleiman.Chart (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm)) (c : ∀ k, ι k) :
    baseRatio y k₀ I c ∈ chartRingOver S y c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«baseRatio_mem» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_baseRatio_mem_71e489582af0
