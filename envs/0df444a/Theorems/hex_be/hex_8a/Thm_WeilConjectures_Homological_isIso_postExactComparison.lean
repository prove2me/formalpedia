-- Prove2me | Theorems.hex_be.hex_8a.Thm_WeilConjectures_Homological_isIso_postExactComparison
-- name    : WeilConjectures.Homological.isIso_postExactComparison
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:19:06.836148+00:00
-- url     : https://prove2.me/theorems/be8a15c4-2e81-5506-9e37-38a8db9818db
-- title:
--   $R(L\circ P)\cong L^+\circ RP$ for an exact $L$
-- statement:
--   For an additive $P$ and an exact $L$, the comparison $R(LP)\to L^+\circ RP$ (`postExactComparison`) is an isomorphism.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (2.2.6) and (2.2.6.1), p. 45 ($G\circ RF$ is a right derived functor of $GF$ when $G$ is exact), and (2.1.1), pp. 38–39. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5c.hex_65.Def_WeilConjectures_Homological_PostExactUnit

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits

variable {A C D : Type*} [Category* A] [Category* C] [Category* D] [Abelian A] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives A]
  (P : A ⥤ C) (L : C ⥤ D) [P.Additive] [L.Additive] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L]

theorem WeilConjectures.Homological.isIso_postExactComparison : IsIso (postExactComparison P L) := by sorry
