-- Prove2me | Theorems.hex_cb.hex_81.Thm_WeilConjectures_Etale_CurveCd_isFinite_of_proper_dimZero
-- name    : WeilConjectures.Etale.CurveCd.isFinite_of_proper_dimZero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:06:08.578727+00:00
-- url     : https://prove2.me/theorems/cb816ebe-ada7-500e-8760-c5f3ced3ec34
-- title:
--   A proper scheme of dimension zero over an algebraically closed field is finite
-- statement:
--   Let $K$ be an algebraically closed field and $c:Z\to\operatorname{Spec}K$ proper, with $Z$ of topological Krull dimension at most $0$. Then $c$ is finite.
-- source:
--   Standard fact (proper and quasi-finite implies finite); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K]

theorem WeilConjectures.Etale.CurveCd.isFinite_of_proper_dimZero {Z : Scheme.{0}} (c : Z ⟶ Spec (.of K)) [IsProper c]
    (hdim : topologicalKrullDim Z ≤ 0) : IsFinite c := by sorry
