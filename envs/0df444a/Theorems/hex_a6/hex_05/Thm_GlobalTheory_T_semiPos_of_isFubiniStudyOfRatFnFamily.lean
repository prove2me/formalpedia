-- Prove2me | Theorems.hex_a6.hex_05.Thm_GlobalTheory_T_semiPos_of_isFubiniStudyOfRatFnFamily
-- name    : GlobalTheory.T.semiPos_of_isFubiniStudyOfRatFnFamily
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T19:14:15.526983+00:00
-- url     : https://prove2.me/theorems/a60583d4-8f32-5067-b62f-c0de9040f790
-- title:
--   T: semi Pos of is Fubini Study Of Rat Fn Family
-- statement:
--   The T construction uses the semi Pos of is Fubini Study Of Rat Fn Family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiPosOfIsFubiniStudyOfRatFnFamilyStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiPosOfIsFubiniStudyOfRatFnFamilyStatement.lean#L10-L11

import Mathlib
import Definitions.hex_af.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiPosOfIsFubiniStudyOfRatFnFamily
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_fd.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiPosOfIsFubiniStudyOfRatFnFamilyStatement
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
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSNef
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.semiPos_of_isFubiniStudyOfRatFnFamily : ∀ (k : Type) [CommRing k] (X : Scheme.{0}) [IsIntegral X] (p : X ⟶ Sp k), ∀ (D : ℕ) (M : HermLB p) (J : Type) [Fintype J] (f : J → X.functionField) (w : J → ℝ), IsFS M f w → M.SemiPos D := by sorry
