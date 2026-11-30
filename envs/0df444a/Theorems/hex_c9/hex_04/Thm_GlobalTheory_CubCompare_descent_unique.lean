-- Prove2me | Theorems.hex_c9.hex_04.Thm_GlobalTheory_CubCompare_descent_unique
-- name    : GlobalTheory.CubCompare.descent_unique
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:33:27.141514+00:00
-- url     : https://prove2.me/theorems/c904bc48-a961-5666-91b5-088723c1acea
-- title:
--   Cub Compare: descent unique
-- statement:
--   The Cub Compare construction uses the descent unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsUniqueRigMulRight.lean#L660-L675
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsUniqueRigMulRight.lean#L660-L675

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

theorem GlobalTheory.CubCompare.descent_unique {L : RigLB G} {c : CubicalStr G L} {N : RigLB B}
    {v : LB.Iso L.L (N.L.pull (CubeMap.ofHom q).F)} {s s' : LB.Gen (lamOn i L.L)} {σ σ' : LB.Gen (L.L.pull i.left)}
    (hs : IsBiextTriv c i s) (hs' : IsBiextTriv c i s') (hσ : σ.IsGen) (hσ' : σ'.IsGen)
    (h : IsDescent L i s σ q N v) (h' : IsDescent L i s' σ' q N v) : s = s' ∧ σ = σ' := by sorry
