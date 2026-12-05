-- Prove2me | Theorems.hex_7d.hex_69.Thm_WeilConjectures_Etale_isDomain_adjoinRoot_X_pow_sub_C
-- name    : WeilConjectures.Etale.isDomain_adjoinRoot_X_pow_sub_C
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:23.302375+00:00
-- url     : https://prove2.me/theorems/7d69a87a-70ac-5d81-b71b-1f1ad3ea792a
-- title:
--   $A[x]/(x^e-\pi)$ is a domain
-- statement:
--   Let $A$ be a discrete valuation ring with uniformizer $\pi$ and $e>0$. Then $A[x]/(x^e-\pi)$ is a domain.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.2 (tag 09EV), p. 343. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open Polynomial IsLocalRing
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  (π : A) (hπ : Irreducible π) (e : ℕ) (he : 0 < e)
include hπ he

theorem WeilConjectures.Etale.isDomain_adjoinRoot_X_pow_sub_C : IsDomain (AdjoinRoot (X ^ e - C π)) := by sorry
