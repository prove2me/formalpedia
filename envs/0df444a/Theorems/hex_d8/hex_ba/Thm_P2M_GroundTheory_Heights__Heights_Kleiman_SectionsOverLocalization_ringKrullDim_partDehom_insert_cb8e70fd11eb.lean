-- Prove2me | Theorems.hex_d8.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ringKrullDim_partDehom_insert_cb8e70fd11eb
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ringKrullDim_partDehom_insert_cb8e70fd11eb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:34:28.531784+00:00
-- url     : https://prove2.me/theorems/d8ba9b12-a9f6-5dd1-b6a2-d7ee61cb8ec7
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization ring Krull Dim part Dehom insert cb8e70fd11eb: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization ring Krull
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization ring Krull Dim part Dehom insert cb8e70fd11eb construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization ring Krull Dim part Dehom insert cb8e70fd11eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RingKrullDimRangeCompAddOneLe.lean#L77-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RingKrullDimRangeCompAddOneLe.lean#L77-L85

import Mathlib
import Definitions.hex_a3.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastTail
import Definitions.hex_3a.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PDegZeroLocalRing
import Definitions.hex_b6.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RingKrullDimRangeCompAddOneLe
import Theorems.hex_80.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ringKrullDim_eq_of_relDim_2d6e7bcb477f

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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver chartRingOver mConeMapOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim ringKrullDim_eq_of_relDim)
noncomputable section
variable {F : Type} [Field F] {K : Type} [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]
  [Algebra F Ω] (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ringKrullDim_partDehom_insert_cb8e70fd11eb (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {s : Finset K} {k : K} (hk : k ∉ s) :
    ringKrullDim (partDehom (F := F) y c (insert k s)).range + 1 ≤ ringKrullDim (partDehom (F := F) y c s).range := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«ringKrullDim_partDehom_insert» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ringKrullDim_partDehom_insert_cb8e70fd11eb
