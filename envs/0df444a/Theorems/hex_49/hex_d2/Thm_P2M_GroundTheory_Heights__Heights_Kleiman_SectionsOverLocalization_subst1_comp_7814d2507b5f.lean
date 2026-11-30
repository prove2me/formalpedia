-- Prove2me | Theorems.hex_49.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_subst1_comp_7814d2507b5f
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_subst1_comp_7814d2507b5f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:37:05.703383+00:00
-- url     : https://prove2.me/theorems/49d22f95-d0e0-54c1-8556-c18c843ce4d6
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization subst1 comp 7814d2507b5f: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization subst1 comp 7814d2507b5f
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization subst1 comp 7814d2507b5f construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization subst1 comp 7814d2507b5f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RingKrullDimRangeCompAddOneLe.lean#L57-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RingKrullDimRangeCompAddOneLe.lean#L57-L70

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_subst1_comp_7814d2507b5f {s : Finset K} {k : K} (hk : k ∉ s) :
    (subst1 (F := F) y c k).comp (partDehom y c s) = partDehom y c (insert k s) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«subst1_comp» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_subst1_comp_7814d2507b5f
