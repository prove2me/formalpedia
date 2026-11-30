-- Prove2me | Theorems.hex_64.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_zpow_mem_secOver_fd2f39146548
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_zpow_mem_secOver_fd2f39146548
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:35:23.709391+00:00
-- url     : https://prove2.me/theorems/64a02150-92a1-5ded-a2ea-8e036ec37133
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod zpow mem sec Over fd2f39146548: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod zpow mem sec Ove
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod zpow mem sec Over fd2f39146548 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod zpow mem sec Over fd2f39146548 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PChartSecMul.lean#L86-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PChartSecMul.lean#L86-L97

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_zpow_mem_secOver_fd2f39146548 (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (δ : K → ℤ) (hδ : ∀ k, 0 ≤ δ k) :
    ∏ k, y ⟨k, c k⟩ ^ δ k ∈ secOver S y δ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«prod_zpow_mem_secOver» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_zpow_mem_secOver_fd2f39146548
