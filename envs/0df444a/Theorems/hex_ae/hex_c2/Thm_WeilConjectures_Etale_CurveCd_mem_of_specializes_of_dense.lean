-- Prove2me | Theorems.hex_ae.hex_c2.Thm_WeilConjectures_Etale_CurveCd_mem_of_specializes_of_dense
-- name    : WeilConjectures.Etale.CurveCd.mem_of_specializes_of_dense
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:06:11.298396+00:00
-- url     : https://prove2.me/theorems/aec2ccc7-590e-5f4a-8934-93852d87e141
-- title:
--   In a noetherian scheme of dimension at most one, a dense open contains every proper generization
-- statement:
--   Let $X$ be a noetherian scheme of topological Krull dimension at most $1$, $U\subseteq X$ a dense open subset, and $x\ne y$ points with $y\rightsquigarrow x$ ($x$ is a specialization of $y$). Then $y\in U$.
--
--   **Formalization Note.** The statement sits in a section with an unused proper morphism $c:Z\to\operatorname{Spec}K$ over an algebraically closed field; it plays no role in the statement.
-- source:
--   Elementary dimension argument; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K]
variable {Z : Scheme.{0}} (c : Z ⟶ Spec (.of K)) [IsProper c]
attribute [local instance] specializationOrder

theorem WeilConjectures.Etale.CurveCd.mem_of_specializes_of_dense {X : Scheme.{0}} [IsNoetherian X]
    (hdim : topologicalKrullDim X ≤ 1) {U : Set X} (hU : IsOpen U) (hd : Dense U) {x y : X}
    (hxy : y ⤳ x) (hne : x ≠ y) : y ∈ U := by sorry
