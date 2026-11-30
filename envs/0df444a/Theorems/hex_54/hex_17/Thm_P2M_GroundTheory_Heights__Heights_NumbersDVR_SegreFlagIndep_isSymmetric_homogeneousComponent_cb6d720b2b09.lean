-- Prove2me | Theorems.hex_54.hex_17.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_isSymmetric_homogeneousComponent_cb6d720b2b09
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_isSymmetric_homogeneousComponent_cb6d720b2b09
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:52:51.501173+00:00
-- url     : https://prove2.me/theorems/54175694-cea5-47e6-9ff2-d3ce9de9d0c8
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep is Symmetric homogeneous Component cb6d720b2b09: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep is Symmetric homogene
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep is Symmetric homogeneous Component cb6d720b2b09 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep is Symmetric homogeneous Component cb6d720b2b09 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/SegreFlagIndepHomogeneousImpliesGeneral.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/SegreFlagIndepHomogeneousImpliesGeneral.lean#L17-L25

import Mathlib
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_ba.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SegreFlagIndepHomogeneousImpliesGeneral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagIndep

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_isSymmetric_homogeneousComponent_cb6d720b2b09 {σ R : Type*} [CommSemiring R] {G : MvPolynomial σ R}
    (hG : G.IsSymmetric) (c : ℕ) : (homogeneousComponent c G).IsSymmetric := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagIndep».«isSymmetric_homogeneousComponent» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_isSymmetric_homogeneousComponent_cb6d720b2b09
