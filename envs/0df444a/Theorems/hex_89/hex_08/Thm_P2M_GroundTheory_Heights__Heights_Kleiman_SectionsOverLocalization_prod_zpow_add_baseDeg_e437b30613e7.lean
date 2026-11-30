-- Prove2me | Theorems.hex_89.hex_08.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_zpow_add_baseDeg_e437b30613e7
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_zpow_add_baseDeg_e437b30613e7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:34:57.010655+00:00
-- url     : https://prove2.me/theorems/89086287-bf0b-5faf-a26a-773e537547a1
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod zpow add base Deg e437b30613e7: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod zpow add base De
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod zpow add base Deg e437b30613e7 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod zpow add base Deg e437b30613e7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PChartSecMul.lean#L18-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PChartSecMul.lean#L18-L31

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_zpow_add_baseDeg_e437b30613e7 (y : (Σ k, ι k) → Ω) (k₀ : K) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0)
    (δ : K → ℤ) (m : ℤ) :
    ∏ k, y ⟨k, c k⟩ ^ (-(δ + m • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀) k) =
      (∏ k, y ⟨k, c k⟩ ^ (-δ k)) * y ⟨k₀, c k₀⟩ ^ (-m) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«prod_zpow_add_baseDeg» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_zpow_add_baseDeg_e437b30613e7
