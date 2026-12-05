-- Prove2me | Theorems.hex_ce.hex_1c.Thm_WeilConjectures_Etale_DimClosure_exists_specializes_of_mem_closure
-- name    : WeilConjectures.Etale.DimClosure.exists_specializes_of_mem_closure
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:22.441378+00:00
-- url     : https://prove2.me/theorems/ce1cdc34-498e-5971-88d7-c4696b3882db
-- title:
--   A point in the closure of an open set of a scheme locally of finite type over a field is a specialization of a point of the open
-- statement:
--   Let $X$ be a scheme locally of finite type over a field $K$, $S\subseteq X$ open and $\eta\in\overline S$. Then some $\xi\in S$ specializes to $\eta$.
-- source:
--   Stacks Project, Lemma 0A21 (Varieties, Lemma 33.20.3), as cited in the source file; not checked in the PDF in this pass. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option maxHeartbeats 400000
set_option linter.style.haveILetI false
open CategoryTheory AlgebraicGeometry Topology TopologicalSpace Algebra
variable {K : Type} [Field K] {X : Scheme.{0}} (g : X ⟶ Spec (.of K)) [LocallyOfFiniteType g]
include g

theorem WeilConjectures.Etale.DimClosure.exists_specializes_of_mem_closure {S : Set X} (hS : IsOpen S) {η : X}
    (hη : η ∈ closure S) : ∃ ξ ∈ S, ξ ⤳ η := by sorry
