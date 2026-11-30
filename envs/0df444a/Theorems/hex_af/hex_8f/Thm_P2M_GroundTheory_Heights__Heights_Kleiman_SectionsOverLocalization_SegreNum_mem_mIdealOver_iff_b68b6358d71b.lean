-- Prove2me | Theorems.hex_af.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_mem_mIdealOver_iff_b68b6358d71b
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_mem_mIdealOver_iff_b68b6358d71b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:32:44.973578+00:00
-- url     : https://prove2.me/theorems/af8ff50c-9853-54f3-a63a-9cd2c1eabc15
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num mem m Ideal Over iff b68b6358d71b: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num mem
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num mem m Ideal Over iff b68b6358d71b construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num mem m Ideal Over iff b68b6358d71b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsNeZeroOfWeight.lean#L210-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsNeZeroOfWeight.lean#L210-L213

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_mem_mIdealOver_iff_b68b6358d71b [Fintype K] (y : (Σ k, ι k) → Ω) {g : MvPolynomial (Σ k, ι k) F} {d : K → ℕ}
    (hg : IsWeightedHomogeneous (NumbersDVR.blockWeight ι) g d) :
    g ∈ mIdealOver F y ↔ aeval y g = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«SegreNum».«mem_mIdealOver_iff» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_mem_mIdealOver_iff_b68b6358d71b
