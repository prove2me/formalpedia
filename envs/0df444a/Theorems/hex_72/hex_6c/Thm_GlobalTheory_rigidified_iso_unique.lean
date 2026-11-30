-- Prove2me | Theorems.hex_72.hex_6c.Thm_GlobalTheory_rigidified_iso_unique
-- name    : GlobalTheory.rigidified_iso_unique
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:46:09.521036+00:00
-- url     : https://prove2.me/theorems/726c9f21-1f45-449d-ae98-241884cef86a
-- title:
--   Global Theory: rigidified iso unique
-- statement:
--   The Global Theory construction uses the rigidified iso unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsoEqOfMapsAlongSection.lean#L68-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsoEqOfMapsAlongSection.lean#L68-L77

import Mathlib
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj

theorem GlobalTheory.rigidified_iso_unique (hG : Out.GlobalFnsSt) {S : Scheme.{0}} (P : Out.PolAV S) {B₀ : Scheme.{0}}
    {M₀ : LB B₀} (hM₀ : M₀.IsLB) (φ : P.A.left ⟶ B₀) (w₁ w₂ : LB.Iso P.L (M₀.pull φ))
    (h₁ : w₁.IsGen) (h₂ : w₂.IsGen) (rig : LB.Gen (P.L.pull (eSec P.A)))
    (r₀ : LB.Gen ((M₀.pull φ).pull (eSec P.A)))
    (m₁ : LB.Gen.Maps (LB.linCombIso w₁ (K := PUnit) (fun _ => eSec P.A) (fun _ => 1)) rig r₀)
    (m₂ : LB.Gen.Maps (LB.linCombIso w₂ (K := PUnit) (fun _ => eSec P.A) (fun _ => 1)) rig r₀) :
    w₁ = w₂ := by sorry
