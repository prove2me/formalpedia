-- Prove2me | Theorems.hex_a9.hex_7c.Thm_SphereOddDegree_opcyclesMap_descOpcycles
-- name    : SphereOddDegree.opcyclesMap_descOpcycles
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:19:52.309455+00:00
-- url     : https://prove2.me/theorems/a97cb873-1bbc-44c4-8682-179ce67dab6c
-- title:
--   Sphere Odd Degree: opcycles Map desc Opcycles
-- statement:
--   The Sphere Odd Degree construction uses the opcycles Map desc Opcycles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularH0PathConnected.lean#L34-L44
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularH0PathConnected.lean#L34-L44

import Definitions.hex_59.hex_68.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularH0
import Definitions.hex_7a.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubChainSubspaceBridge
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Mathlib
import Definitions.hex_ae.hex_02.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularH0PathConnected
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.opcyclesMap_descOpcycles {C : Type*} [Category C] [Abelian C] {K L : HomologicalComplex C (ComplexShape.down ℕ)} (φ : K ⟶ L)
    {A : C} (kL : L.X 0 ⟶ A) (kK : K.X 0 ⟶ A)
    (prev_zero : (ComplexShape.down ℕ).prev 0 = 1)
    (hkL : L.d 1 0 ≫ kL = 0) (hkK : K.d 1 0 ≫ kK = 0)
    (h_comm : φ.f 0 ≫ kL = kK) :
    HomologicalComplex.opcyclesMap φ 0 ≫ L.descOpcycles kL 1 prev_zero hkL =
      K.descOpcycles kK 1 prev_zero hkK := by sorry
