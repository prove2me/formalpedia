-- Prove2me | Theorems.hex_c9.hex_3c.Thm_GlobalTheory_VolBr_Pair_unitAt_div_of_isRatSec
-- name    : GlobalTheory.VolBr.Pair.unitAt_div_of_isRatSec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T19:05:05.657554+00:00
-- url     : https://prove2.me/theorems/c93ca242-5ae7-59e3-8747-d5101d6900d7
-- title:
--   Pair: unit At div of is Rat Sec
-- statement:
--   The Pair construction uses the unit At div of is Rat Sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RepresentsBaseBundlesAndTrivial.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RepresentsBaseBundlesAndTrivial.lean#L21-L26

import Mathlib
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_a6.hex_a0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolGe_c283be8826040447
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_2c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentsBaseBundlesAndTrivial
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
open GlobalTheory GlobalTheory.VolBr
variable {k : Type} [CommRing k] {X : Scheme.{0}} [IsIntegral X] {p : X ⟶ Sp k}
open GlobalTheory.VolBr.Pair

theorem GlobalTheory.VolBr.Pair.unitAt_div_of_isRatSec (M : HermLB p) {ρ : M.B.ι → X.functionFieldˣ} (hρ : IsRatSec M.B ρ)
    {x : X} {c i : M.B.ι} (hc : x ∈ M.B.U c) (hi : x ∈ M.B.U i) :
    UnitAt x ((ρ c : X.functionField) / (ρ i : X.functionField)) := by sorry
