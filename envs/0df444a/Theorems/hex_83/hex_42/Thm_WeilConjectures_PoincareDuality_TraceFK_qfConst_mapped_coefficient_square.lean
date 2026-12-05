-- Prove2me | Theorems.hex_83.hex_42.Thm_WeilConjectures_PoincareDuality_TraceFK_qfConst_mapped_coefficient_square
-- name    : WeilConjectures.PoincareDuality.TraceFK.qfConst_mapped_coefficient_square
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:34:18.360571+00:00
-- url     : https://prove2.me/theorems/8342fe02-8c34-5463-8a99-37ff7fc0107e
-- title:
--   The constant trace and coefficient maps
-- statement:
--   The trace on constant sheaves commutes with maps of coefficient groups in a cartesian situation.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_a3.hex_e1.Def_WeilConjectures_TraceFormula_AdditivityLinkBase

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (sqPullIso)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
local notation "PB" => smallEtalePullback
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.qfConst_mapped_coefficient_square {U P Y U' P' Y' : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
    [IsOpenImmersion j] [IsOpenImmersion j']
    {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
    (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)
    (A : Ab.{1}) {D : Type*} [Category* D] (H : SmallEtaleAbelianSheaf P' ⥤ D) :
    let f := j ≫ p
    let f' := j' ≫ p'
    let k := (shriekCartesianIso j i u j' hJ).hom
    let s := (sqPullIso f v f' u (hJ.paste_vert hP).w.symm).hom.app (const Y A)
    H.map ((PB i).map ((shriek j).map (constIso f A).inv)) ≫
      H.map (k.app ((PB f).obj (const Y A)) ≫ (shriek j').map s) ≫
      H.map ((shriek j').map ((PB f').map (constIso v A).hom)) =
    H.map (k.app (const U A) ≫ (shriek j').map (constIso u A).hom) ≫
      H.map ((shriek j').map (constIso f' A).inv) := by sorry
