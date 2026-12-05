-- Prove2me | Theorems.hex_7c.hex_5b.Thm_WeilConjectures_Etale_CurveCd_topologicalKrullDim_le_zero_of_range
-- name    : WeilConjectures.Etale.CurveCd.topologicalKrullDim_le_zero_of_range
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:06:14.07966+00:00
-- url     : https://prove2.me/theorems/7c5bd15c-7c84-5f5a-8b06-43775aac2add
-- title:
--   The complement of a dense open in a scheme of dimension at most one has dimension zero
-- statement:
--   Let $X$ be a noetherian scheme of dimension at most $1$, $U\subseteq X$ a dense open, and $i:Y\to X$ a closed immersion with image $X\setminus U$. Then $\dim Y\le 0$.
--
--   **Formalization Note.** The statement sits in a section with an unused proper morphism $c:Z\to\operatorname{Spec}K$; it plays no role.
-- source:
--   Elementary dimension argument; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K]
variable {Z : Scheme.{0}} (c : Z ⟶ Spec (.of K)) [IsProper c]
attribute [local instance] specializationOrder

theorem WeilConjectures.Etale.CurveCd.topologicalKrullDim_le_zero_of_range {X Y : Scheme.{0}} [IsNoetherian X] (i : Y ⟶ X)
    [IsClosedImmersion i] (hdim : topologicalKrullDim X ≤ 1) {U : Set X} (hU : IsOpen U)
    (hd : Dense U) (hi : Set.range i.base = Uᶜ) : topologicalKrullDim Y ≤ 0 := by sorry
