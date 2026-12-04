-- Prove2me | Theorems.hex_7c.hex_f0.Thm_P2M_GroundTheory_Heights__Theta_WmSysEquiv_addEquivAddHaarChar_eq_of_preimage_bb1b029ed37f
-- name    : P2M_GroundTheory_Heights__Theta_WmSysEquiv_addEquivAddHaarChar_eq_of_preimage_bb1b029ed37f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:47:06.80706+00:00
-- url     : https://prove2.me/theorems/7cf0e4be-04f2-5898-8b0e-8afde113056f
-- title:
--   P2 M Ground Theory Heights  Theta Wm Sys Equiv add Equiv Add Haar Char eq of preimage bb1b029ed37f: P2 M Ground Theory Heights  Theta Wm Sys Equiv add Equiv Add Haar Char eq of preimage bb1b029ed37f
-- statement:
--   The P2 M Ground Theory Heights  Theta Wm Sys Equiv add Equiv Add Haar Char eq of preimage bb1b029ed37f construction uses the P2 M Ground Theory Heights  Theta Wm Sys Equiv add Equiv Add Haar Char eq of preimage bb1b029ed37f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/SchroedingerTranslates/WmSysEquivDet.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/SchroedingerTranslates/WmSysEquivDet.lean#L22-L27

import Mathlib
import Definitions.hex_f5.hex_37.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_WmSysObjects
import Definitions.hex_99.hex_fa.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_ExistsInverseFontaineElementMemFilNegOne
import Definitions.hex_9b.hex_6c.Def_GroundTheory_HeightsAndTheta_Theta_LocallyCompactField_Countability
import Definitions.hex_b2.hex_c4.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_WmSysEquivDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.WmSysEquiv
open MeasureTheory Measure Topology Filter Set
open scoped NNReal ENNReal Pointwise
set_option linter.unusedSectionVars false
variable {G : Type*} [AddGroup G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalAddGroup G] [LocallyCompactSpace G]

theorem P2M_GroundTheory_Heights__Theta_WmSysEquiv_addEquivAddHaarChar_eq_of_preimage_bb1b029ed37f (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular]
    (φ : G ≃ₜ+ G) {S : Set G} {c : ℝ≥0} (h0 : μ (φ ⁻¹' S) ≠ 0) (htop : μ (φ ⁻¹' S) ≠ ∞)
    (h : (c : ℝ≥0∞) * μ (φ ⁻¹' S) = μ S) : addEquivAddHaarChar φ = c := by sorry

alias «GroundTheory».«Heights₂».«Theta».«WmSysEquiv».«addEquivAddHaarChar_eq_of_preimage» := P2M_GroundTheory_Heights__Theta_WmSysEquiv_addEquivAddHaarChar_eq_of_preimage_bb1b029ed37f
