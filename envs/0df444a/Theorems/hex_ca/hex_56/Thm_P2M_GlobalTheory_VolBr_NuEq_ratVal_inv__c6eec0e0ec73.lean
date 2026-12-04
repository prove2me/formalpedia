-- Prove2me | Theorems.hex_ca.hex_56.Thm_P2M_GlobalTheory_VolBr_NuEq_ratVal_inv__c6eec0e0ec73
-- name    : P2M_GlobalTheory_VolBr_NuEq_ratVal_inv__c6eec0e0ec73
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T19:06:01.325381+00:00
-- url     : https://prove2.me/theorems/ca566b87-a2bd-5e00-84cb-34989258b502
-- title:
--   P2 M Global Theory Vol Br Nu Eq rat Val inv  c6eec0e0ec73: P2 M Global Theory Vol Br Nu Eq rat Val inv  c6eec0e0ec73
-- statement:
--   The P2 M Global Theory Vol Br Nu Eq rat Val inv  c6eec0e0ec73 construction uses the P2 M Global Theory Vol Br Nu Eq rat Val inv  c6eec0e0ec73 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermLineBundlePairNormIndependentOfFrames.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermLineBundlePairNormIndependentOfFrames.lean#L26-L30

import Mathlib
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_a6.hex_a0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolGe_c283be8826040447
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_6e.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermLineBundlePairNormIndependentOfFrames
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VolBr GlobalTheory.VolBr.NuEq
variable {k : Type} [CommRing k] {X : Scheme.{0}} [IsIntegral X] {p : X ⟶ Sp k} {σ : k →+* ℂ}
  {y : CxPts p σ}

theorem P2M_GlobalTheory_VolBr_NuEq_ratVal_inv__c6eec0e0ec73 {f : X.functionField} (hf : UnitAt (under y) f) :
    ratVal f⁻¹ y = (ratVal f y)⁻¹ := by sorry

alias «GlobalTheory».«VolBr».«NuEq».«ratVal_inv'» := P2M_GlobalTheory_VolBr_NuEq_ratVal_inv__c6eec0e0ec73
