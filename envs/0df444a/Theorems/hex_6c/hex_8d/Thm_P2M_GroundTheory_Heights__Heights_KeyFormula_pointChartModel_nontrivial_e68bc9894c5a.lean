-- Prove2me | Theorems.hex_6c.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_pointChartModel_nontrivial_e68bc9894c5a
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_pointChartModel_nontrivial_e68bc9894c5a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:09:07.34127+00:00
-- url     : https://prove2.me/theorems/6c8ddfe4-d55d-59d0-838a-bc63312da85d
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula point Chart Model nontrivial e68bc9894c5a: P2 M Ground Theory Heights  Heights Key Formula point Chart Model nontrivial e68bc9894c5a
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula point Chart Model nontrivial e68bc9894c5a construction uses the P2 M Ground Theory Heights  Heights Key Formula point Chart Model nontrivial e68bc9894c5a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/ResidueChartModel.lean#L156-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/ResidueChartModel.lean#L156-L162

import Mathlib
import Definitions.hex_67.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_ThetaKeyFormula_ZeroSetFinite
import Definitions.hex_83.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CoordIdealIsMultiProjPrime
import Definitions.hex_ca.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_ResidueChartModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.KeyFormula
open Complex Matrix MvPolynomial
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman (Poly GradedMod Xprod polyPiece polyGraded)
noncomputable section
attribute [instance] ResidueChartModel.grp ResidueChartModel.modP ResidueChartModel.modC
  ResidueChartModel.tower

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_pointChartModel_nontrivial_e68bc9894c5a :
    Nontrivial pointChartModel.M ∧ pointChartModel.ι (1 : Poly ℂ 0) ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«pointChartModel_nontrivial» := P2M_GroundTheory_Heights__Heights_KeyFormula_pointChartModel_nontrivial_e68bc9894c5a
