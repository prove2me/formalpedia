-- Prove2me | Theorems.hex_aa.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSecGlue_prod_zpow_neg_d12b182c0301
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSecGlue_prod_zpow_neg_d12b182c0301
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:32:41.487743+00:00
-- url     : https://prove2.me/theorems/aa7f9d2b-890a-533b-a3a2-8cb0bdc6a976
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sec Glue prod zpow neg d12b182c0301: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sec Glue prod
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sec Glue prod zpow neg d12b182c0301 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sec Glue prod zpow neg d12b182c0301 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsPowOfMemCellSec.lean#L78-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsPowOfMemCellSec.lean#L78-L90

import Mathlib
import Definitions.hex_34.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideTer
import Definitions.hex_2c.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsPowOfMemCellSec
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
open ReciprocityTheory.ChartRestriction.G.Geo (MRingOver IsMultiHomog)
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver chartRingOver cellMon)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RowSecGlue
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  [Algebra S Ω]
variable [LinearOrder K] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSecGlue_prod_zpow_neg_d12b182c0301 (Y : K → Ω) (hY : ∀ k, Y k ≠ 0) (k₀ : K) (γ : K → ℤ) (m : ℕ) :
    ∏ k, Y k ^ (-(γ + (m : ℤ) • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀) k) = (∏ k, Y k ^ γ k)⁻¹ * (Y k₀ ^ m)⁻¹ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«RowSecGlue».«prod_zpow_neg» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSecGlue_prod_zpow_neg_d12b182c0301
