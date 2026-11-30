-- Prove2me | Theorems.hex_b9.hex_c6.Thm_OAI_DiagonalZonotope_centered_eq_support_halfspaces
-- name    : OAI.DiagonalZonotope.centered_eq_support_halfspaces
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T01:46:28.48552+00:00
-- url     : https://prove2.me/theorems/b9c6dbba-8579-4cb0-ac71-f39595d47ece
-- title:
--   The centered diagonal zonotope is cut out by its support inequalities
-- statement:
--   Let $\iota$ be a finite index set and work in $\mathbb{R}^\iota$, with all-ones vector $\mathbf 1$. The diagonal zonotope is the Minkowski sum of the unit cube $Q=[0,1]^\iota$ and the diagonal segment from $0$ to $\mathbf 1$,
--   $$
--   Z=\{\,q+t\,\mathbf 1:\ q\in Q,\ t\in[0,1]\,\},
--   $$
--   and its centered translate is $Z_0=Z-\mathbf 1=\{x:\ x+\mathbf 1\in Z\}$, which is symmetric about the origin. For $u\in\mathbb{R}^\iota$ write
--   $$
--   h(u)=\frac12\Bigl(\sum_{i\in\iota}|u_i|+\Bigl|\sum_{i\in\iota}u_i\Bigr|\Bigr).
--   $$
--   Then $Z_0$ is exactly the set of points satisfying all the corresponding support inequalities:
--   $$
--   Z_0=\Bigl\{x\in\mathbb{R}^\iota:\ \sum_{i\in\iota}u_i\,x_i\le h(u)\ \text{ for all } u\in\mathbb{R}^\iota\Bigr\}.
--   $$
--
--   Thus $h$ is the support function of $Z_0$, and $Z_0$ is the intersection of the halfspaces $\{x:\langle u,x\rangle\le h(u)\}$ over all directions $u$. Since a projection body is by definition also an intersection of halfspaces indexed by directions, this is the description through which $Z_0$ (suitably scaled) is recognized as the projection body of a simplex.
--
--   **Formalization Note** $Z_0$ is `centered` in `ι → ℝ`; the statement assumes `[Fintype ι]` and `[DecidableEq ι]`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Geometry/Zonotope/Halfspaces.lean#L39-L69

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Definitions.hex_b5.hex_95.Def_ProjectionCounterexample
import Definitions.hex_63.hex_01.Def_OAI_Geometry_ProjectionBody_GeometryDefinitions
import Definitions.hex_e0.hex_66.Def_OAI_Geometry_ProjectionBody_ConvexGeometry
import Definitions.hex_44.hex_64.Def_OAI_Geometry_ProjectionBody_FacetCover
import Definitions.hex_ce.hex_0c.Def_OAI_Geometry_ProjectionBody_SimplexFacets
import Definitions.hex_0f.hex_b9.Def_OAI_Geometry_ProjectionBody_ProductFacets
import Definitions.hex_cc.hex_54.Def_OAI_Geometry_ProjectionBody_FacetCoordinates
import Definitions.hex_e7.hex_7c.Def_OAI_Geometry_ProjectionBody_GraphChart
import Definitions.hex_5a.hex_96.Def_OAI_Geometry_ProjectionBody_SimplexFacetCharts
import Definitions.hex_2a.hex_c1.Def_OAI_Geometry_Zonotope_Decomposition
import Definitions.hex_29.hex_4f.Def_OAI_Geometry_Zonotope_Support

open OAI OAI.DiagonalZonotope
open Set
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem OAI.DiagonalZonotope.centered_eq_support_halfspaces :
    (centered : Set (ι → ℝ)) =
      {x | ∀ u : ι → ℝ, (∑ i, u i * x i) ≤
        ((∑ i, |u i|) + |∑ i, u i|) / 2} := by sorry
