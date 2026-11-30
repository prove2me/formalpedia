-- Prove2me | Theorems.hex_c7.hex_33.Thm_GlobalTheory_CubCompare_isWeightGen_inv
-- name    : GlobalTheory.CubCompare.isWeightGen_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:36:43.69616+00:00
-- url     : https://prove2.me/theorems/c7335e42-1dbe-5c8d-b739-0033f316af73
-- title:
--   Cub Compare: is Weight Gen inv
-- statement:
--   The Cub Compare construction uses the is Weight Gen inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsUniqueRigMulRight.lean#L383-L387
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsUniqueRigMulRight.lean#L383-L387

import Mathlib
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_CubicalSymmetricTriv
import Definitions.hex_d1.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsAffineWeightUnits
import Definitions.hex_18.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueRigMulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.UU GlobalTheory.IndefiniteRowSideFullHecke.CubicalSymmetricTriv
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CubCompare
variable {S S' : Scheme.{0}}
variable {X : Type} [AddCommGroup X] {G : Over S} [GrpObj G]

theorem GlobalTheory.CubCompare.isWeightGen_inv {i : splitTorus S X ⟶ G} {χ : X} {Y : Scheme.{0}} {M : LB Y} {K : Type} [Fintype K]
    {φ : K → (G.left ⟶ Y)} {ε : K → ℤ} {u : LB.Gen (LB.LinComb M φ ε)} (h : IsWeightGen i χ M φ ε u) :
    IsWeightGen i (-χ) M φ (fun k => -ε k) (LB.invGen M φ ε u) := by sorry
