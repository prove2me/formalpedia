-- Prove2me | Theorems.hex_81.hex_b4.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNormGeneric_unit_product
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartNormGeneric_unit_product
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:12:33.621874+00:00
-- url     : https://prove2.me/theorems/81b45131-19b8-5190-8fc6-51721f5436f6
-- title:
--   The generic norm splits over the components of the preimage
-- statement:
--   On a chart $d$ of $Y$, the generic norm of $z$ is the product over the components of the preimage of the norms of the corresponding finite extensions of fraction fields.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_af.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorGenericPieces
import Definitions.hex_5f.hex_64.Def_WeilConjectures_PoincareDuality_TraceFKChartFractionSquare

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
open scoped BigOperators
variable {k : Type} [Field k] {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsFinite f] [IsDominant f]
  (cX : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 cX]
  (d : ChartData Y)
attribute [local instance] WeilConjectures.Etale.ChartData.alg WeilConjectures.Curve.rightAlg
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.chartNormGeneric_unit_product
    [IsFinite (Spec.map (chartFunctionFieldMap f))]
    [Flat (Spec.map (chartFunctionFieldMap f))]
    (z : ToType (((smallEtalePushforward f).obj (Gpush X)).obj.obj (op d.obj))) :
    let : Fintype (_root_.ConnectedComponents (chartDivisorCover f d).left) := Fintype.ofFinite _
    Units.map d.ψ.toMonoidHom (Gm.unit (Spec Y.functionField)
      ((chartNormGeneric f).hom.app (op d.obj) z)) =
    ∏ i : _root_.ConnectedComponents (chartDivisorCover f d).left,
      (let D := chartDivisorCoverData f cX d i
       let : Algebra d.L D.L := (chartFractionMap D d (chartDivisorGenericMap f cX d i)).toAlgebra
       let s := (Gpush X).obj.map (chartDivisorCoverInclusion f cX d i).op z
       Units.map (Algebra.norm d.L) (Units.map D.ψ.toMonoidHom (Gm.unit (Spec X.functionField) s))) := by sorry
