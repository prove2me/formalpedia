-- Prove2me | Theorems.hex_4d.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelChangeGen_prod_twist_25f04a9f2868
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelChangeGen_prod_twist_25f04a9f2868
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:32:38.136701+00:00
-- url     : https://prove2.me/theorems/4ded35b6-695b-5811-9cca-9aed420c00ca
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Change Gen prod twist 25f04a9f2868: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Change Gen
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Change Gen prod twist 25f04a9f2868 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Change Gen prod twist 25f04a9f2868 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MemChartOfMemSecOver.lean#L62-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MemChartOfMemSecOver.lean#L62-L80

import Mathlib
import Definitions.hex_38.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OneMemSecOverZero
import Definitions.hex_dd.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraMore
import Definitions.hex_5f.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockComp
import Definitions.hex_8d.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemChartOfMemSecOver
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.ModelChangeGen
variable {F : Type} [Field F] {Ω : Type} [Field Ω] [Algebra F Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelChangeGen_prod_twist_25f04a9f2868 {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} (y : (Σ k, ι k) → Ω)
    (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (β : K → ℤ) (k₀ : K) (m : ℕ) :
    ∏ k, y ⟨k, c k⟩ ^ (-(β + (m : ℤ) • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀) k) =
      (∏ k, y ⟨k, c k⟩ ^ (-β k)) * (y ⟨k₀, c k₀⟩ ^ m)⁻¹ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«ModelChangeGen».«prod_twist» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelChangeGen_prod_twist_25f04a9f2868
