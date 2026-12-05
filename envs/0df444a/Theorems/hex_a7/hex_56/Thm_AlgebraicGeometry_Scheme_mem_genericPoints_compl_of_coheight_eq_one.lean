-- Prove2me | Theorems.hex_a7.hex_56.Thm_AlgebraicGeometry_Scheme_mem_genericPoints_compl_of_coheight_eq_one
-- name    : AlgebraicGeometry.Scheme.mem_genericPoints_compl_of_coheight_eq_one
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:22.622065+00:00
-- url     : https://prove2.me/theorems/a756a4b2-ddff-50c8-b491-4cd7d74c2284
-- title:
--   Points of coheight one outside an open are generic points of the complement
-- statement:
--   Let $X$ be an irreducible scheme, $U\subseteq X$ a nonempty open and $x\notin U$ a point of coheight $1$ (the closure of $x$ has codimension $1$). Then $x$ is a generic point of the closed subset $X\setminus U$.
-- source:
--   Stacks Project, chapter Varieties (chapter PDF compiled 2026-07-14), Lemma 28.1 (tag 04L4) and its proof, p. 51–52. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open AlgebraicGeometry.Scheme
set_option autoImplicit false
universe u
open AlgebraicGeometry TopologicalSpace Order CategoryTheory Opposite

theorem AlgebraicGeometry.Scheme.mem_genericPoints_compl_of_coheight_eq_one
    {X : Scheme.{u}} [IrreducibleSpace X] (U : X.Opens) [Nonempty U] {x : X}
    (hx : Order.coheight x = 1) (hxU : x ∉ U) :
    (⟨x, hxU⟩ : ↥((U : Set X)ᶜ)) ∈ genericPoints ↥((U : Set X)ᶜ) := by sorry
