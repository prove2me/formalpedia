-- Prove2me | Theorems.hex_55.hex_71.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pow_div_xProd_mem_f76b26a8f733
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pow_div_xProd_mem_f76b26a8f733
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:34:09.415924+00:00
-- url     : https://prove2.me/theorems/557161a0-b876-51be-9a22-227d679969f5
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization pow div x Prod mem f76b26a8f733: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization pow div x Prod mem f76b26
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization pow div x Prod mem f76b26a8f733 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization pow div x Prod mem f76b26a8f733 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PChartSecGen.lean#L102-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PChartSecGen.lean#L102-L108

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
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pow_div_xProd_mem_f76b26a8f733 (I : Kleiman.Chart x) (a : Fin (N + 1)) :
    x a ^ I.1.card / Kleiman.xProd I ∈ Kleiman.chartRing S x I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«pow_div_xProd_mem» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pow_div_xProd_mem_f76b26a8f733
