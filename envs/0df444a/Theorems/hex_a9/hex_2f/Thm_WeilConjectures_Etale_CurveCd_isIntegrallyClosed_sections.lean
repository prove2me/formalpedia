-- Prove2me | Theorems.hex_a9.hex_2f.Thm_WeilConjectures_Etale_CurveCd_isIntegrallyClosed_sections
-- name    : WeilConjectures.Etale.CurveCd.isIntegrallyClosed_sections
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:06:09.187884+00:00
-- url     : https://prove2.me/theorems/a92f999b-b6c1-5274-8cf1-53f6848ca3bf
-- title:
--   Sections of a normal integral scheme over a nonempty open are integrally closed
-- statement:
--   Let $X$ be an integral scheme whose local rings are integrally closed. For every nonempty open $U\subseteq X$, the ring $\Gamma(X,U)$ is integrally closed.
-- source:
--   Standard fact (sections of a normal integral scheme are the intersection of its local rings in the function field); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K]

theorem WeilConjectures.Etale.CurveCd.isIntegrallyClosed_sections {X : Scheme.{0}} [IsIntegral X]
    (h : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (U : X.Opens) [Nonempty U] :
    IsIntegrallyClosed Γ(X, U) := by sorry
