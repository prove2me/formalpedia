-- Prove2me | Theorems.hex_97.hex_0c.Thm_GlobalTheory_ConstFrame_valR_g_self
-- name    : GlobalTheory.ConstFrame.valR_g_self
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:44:42.895642+00:00
-- url     : https://prove2.me/theorems/970c9ae6-8cbe-5fa2-91da-ebb6c85a6e69
-- title:
--   Const Frame: val R g self
-- statement:
--   The Const Frame construction uses the val R g self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ConstantPointFrameIsFrameWithRigidification.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ConstantPointFrameIsFrameWithRigidification.lean#L14-L18

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c4.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IdealPart
import Definitions.hex_a3.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstPtsAddSmul
import Definitions.hex_00.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantPointFrameIsFrameWithRigidification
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
open GlobalTheory GlobalTheory.ConstFrame

theorem GlobalTheory.ConstFrame.valR_g_self {A : Type} [CommRing A] [IsLocalRing A] {Z : Scheme.{0}} {L : LB Z} (hL : L.IsLB) (x : Sp A ⟶ Z)
    (j : L.ι) (h : ⊤ ≤ x ⁻¹ᵁ L.U j) : valR x (L.U j ⊓ L.U j) (L.g j j).val = 1 := by sorry
