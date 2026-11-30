-- Prove2me | Theorems.hex_bc.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_exists_ne_zero_of_weight_5a7775875f5d
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_exists_ne_zero_of_weight_5a7775875f5d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:32:44.326907+00:00
-- url     : https://prove2.me/theorems/bc5ae0b5-c901-52b7-acd8-144d7e69e8ec
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num exists ne zero of weight 5a7775875f5d: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num exists ne zero of weight 5a7775875f5d construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num exists ne zero of weight 5a7775875f5d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsNeZeroOfWeight.lean#L37-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsNeZeroOfWeight.lean#L37-L48

import Mathlib
import Definitions.hex_a3.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailExtra
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Definitions.hex_12.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsNeZeroOfWeight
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
open MvPolynomial Filter
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum
variable {F : Type} [Field F] {K : Type} [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]
  [Algebra F Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_exists_ne_zero_of_weight_5a7775875f5d {a : (Σ k, ι k) →₀ ℕ} {k : K}
    (h : Finsupp.weight (NumbersDVR.blockWeight ι) a k ≠ 0) : ∃ i, a ⟨k, i⟩ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«SegreNum».«exists_ne_zero_of_weight» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_exists_ne_zero_of_weight_5a7775875f5d
