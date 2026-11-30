-- Prove2me | Theorems.hex_b1.hex_8f.Thm_GlobalTheory_CubCompare_isCPMap_iff_descent
-- name    : GlobalTheory.CubCompare.isCPMap_iff_descent
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:33:28.74606+00:00
-- url     : https://prove2.me/theorems/b18f587f-9dba-588b-9461-840f1fb17b9c
-- title:
--   Cub Compare: is CPMap iff descent
-- statement:
--   The Cub Compare construction uses the is CPMap iff descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsUniqueRigMulRight.lean#L677-L685
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsUniqueRigMulRight.lean#L677-L685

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
variable {G H B : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj H] [IsCommMonObj H] [GrpObj B] [IsCommMonObj B]
  {i : H ⟶ G} [IsMonHom i] {q : G ⟶ B} [IsMonHom q] {P : CP G} {M : CP B} {w : LB.Iso P.L.L (M.L.L.pull q.left)}

theorem GlobalTheory.CubCompare.isCPMap_iff_descent (hq : q.left ≫ B.hom = G.hom ≫ 𝟙 S) (hk : i ≫ q = 1) :
    IsCPMap P M (𝟙 S) q.left hq w ↔ ∃! p : LB.Gen (lamOn i P.L.L) × LB.Gen (P.L.L.pull i.left),
      IsBiextTriv P.c i p.1 ∧ IsCubTriv P.c i p.2 ∧ IsEven (toCubSym P) i p.2 ∧ Induces i p.2 p.1 ∧
        IsCubSymDescent (toCubSym P) i p.1 p.2 q (toCubSym M) w := by sorry
