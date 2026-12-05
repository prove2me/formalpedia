-- Prove2me | Theorems.hex_68.hex_da.Thm_WeilConjectures_Etale_isLocalRing_adjoinRoot_X_pow_sub_C
-- name    : WeilConjectures.Etale.isLocalRing_adjoinRoot_X_pow_sub_C
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:32.677084+00:00
-- url     : https://prove2.me/theorems/68da755b-b612-5ad8-93f8-28cd7e52fd54
-- title:
--   $A[x]/(x^e-\pi)$ is local
-- statement:
--   Let $A$ be a discrete valuation ring with uniformizer $\pi$ and $e>0$. Then $A[x]/(x^e-\pi)$ is a local ring.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.2 (tag 09EV), p. 343. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open Polynomial IsLocalRing
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  (π : A) (hπ : Irreducible π) (e : ℕ) (he : 0 < e)
include hπ he

theorem WeilConjectures.Etale.isLocalRing_adjoinRoot_X_pow_sub_C : IsLocalRing (AdjoinRoot (X ^ e - C π)) := by sorry
