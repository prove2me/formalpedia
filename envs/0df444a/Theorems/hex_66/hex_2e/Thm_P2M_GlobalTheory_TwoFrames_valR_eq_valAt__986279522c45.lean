-- Prove2me | Theorems.hex_66.hex_2e.Thm_P2M_GlobalTheory_TwoFrames_valR_eq_valAt__986279522c45
-- name    : P2M_GlobalTheory_TwoFrames_valR_eq_valAt__986279522c45
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:34:44.561169+00:00
-- url     : https://prove2.me/theorems/662e7253-1914-51db-bb08-8fd174e587d9
-- title:
--   P2 M Global Theory Two Frames val R eq val At  986279522c45: P2 M Global Theory Two Frames val R eq val At  986279522c45
-- statement:
--   The P2 M Global Theory Two Frames val R eq val At  986279522c45 construction uses the P2 M Global Theory Two Frames val R eq val At  986279522c45 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TwoRigidifiedThetaFramesOnFibre.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TwoRigidifiedThetaFramesOnFibre.lean#L16-L18

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c4.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IdealPart
import Definitions.hex_cc.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsValuesLineFibre
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_47.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TwoRigidifiedThetaFramesOnFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.TwoFrames

theorem P2M_GlobalTheory_TwoFrames_valR_eq_valAt__986279522c45 {X : Scheme.{0}} (x : Sp ℂ ⟶ X) (U : X.Opens) (f : Γ(X, U)) : valR x U f = valAt' x U f := by sorry

alias «GlobalTheory».«TwoFrames».«valR_eq_valAt'» := P2M_GlobalTheory_TwoFrames_valR_eq_valAt__986279522c45
