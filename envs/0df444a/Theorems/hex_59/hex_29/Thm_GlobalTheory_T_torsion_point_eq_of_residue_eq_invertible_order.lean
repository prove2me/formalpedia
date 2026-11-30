-- Prove2me | Theorems.hex_59.hex_29.Thm_GlobalTheory_T_torsion_point_eq_of_residue_eq_invertible_order
-- name    : GlobalTheory.T.torsion_point_eq_of_residue_eq_invertible_order
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:51:02.863761+00:00
-- url     : https://prove2.me/theorems/59294b88-dcd6-5cf4-9294-670850060862
-- title:
--   T: torsion point eq of residue eq invertible order
-- statement:
--   The T construction uses the torsion point eq of residue eq invertible order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPointEqOfResidueEqInvertibleOrderStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPointEqOfResidueEqInvertibleOrderStatement.lean#L11-L12

import Mathlib
import Definitions.hex_17.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointEqOfResidueEqInvertibleOrder
import Definitions.hex_d2.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPureBCId
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_eb.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointEqOfResidueEqInvertibleOrderStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PureLift
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.torsion_point_eq_of_residue_eq_invertible_order : ∀ (S : Type) [CommRing S] (P : Out.PolAV (Sp S)) (T : Type) [CommRing T] [IsLocalRing T] (b : S →+* T) (n : ℕ), IsUnit (n : T) → ∀ x y : Over.mk (spMap b) ⟶ P.A, x ^ n = 1 → y ^ n = 1 → spMap (IsLocalRing.residue T) ≫ x.left = spMap (IsLocalRing.residue T) ≫ y.left → x = y := by sorry
