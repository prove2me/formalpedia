-- Prove2me | Theorems.hex_b9.hex_b0.Thm_AlgebraicGeometry_units_quotient_constants_fg_of_isIntegral
-- name    : AlgebraicGeometry.units_quotient_constants_fg_of_isIntegral
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:28.500854+00:00
-- url     : https://prove2.me/theorems/b9b09685-d574-513f-8463-dff1b671ec5e
-- title:
--   $\mathcal O(X)^\times/k^\times$ is a finitely generated abelian group
-- statement:
--   Let $k$ be algebraically closed and $X$ an integral scheme locally of finite type over $k$. Then $\Gamma(X,\mathcal O_X)^\times/k^\times$ is a finitely generated group.
-- source:
--   Stacks Project, chapter Varieties (chapter PDF compiled 2026-07-14), Lemma 28.2 (tag 04L5) and its proof, p. 52. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_04.hex_89.Def_AlgebraicGeometry_Scheme_BoundaryUnits_BoundaryUnitsFiniteGeneration

open AlgebraicGeometry
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.BoundaryUnits

theorem AlgebraicGeometry.units_quotient_constants_fg_of_isIntegral
    (k : Type u) [hk : Field k] [hkclosed : IsAlgClosed k]
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [hXint : IsIntegral X] [hf : LocallyOfFiniteType f] :
    Group.FG (Γ(X, ⊤)ˣ ⧸ constantUnits k X f ⊤) := by sorry
