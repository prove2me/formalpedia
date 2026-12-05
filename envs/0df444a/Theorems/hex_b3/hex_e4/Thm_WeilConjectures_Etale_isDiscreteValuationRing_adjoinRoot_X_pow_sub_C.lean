-- Prove2me | Theorems.hex_b3.hex_e4.Thm_WeilConjectures_Etale_isDiscreteValuationRing_adjoinRoot_X_pow_sub_C
-- name    : WeilConjectures.Etale.isDiscreteValuationRing_adjoinRoot_X_pow_sub_C
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T03:44:04.521315+00:00
-- url     : https://prove2.me/theorems/b3e4e2ce-59be-5dbe-9663-ed64560d5d08
-- title:
--   $A[x]/(x^e-\pi)$ is a discrete valuation ring with uniformizer $x$
-- statement:
--   Let $A$ be a discrete valuation ring with uniformizer $\pi$ and $e>0$. Then $A[x]/(x^e-\pi)$ is a discrete valuation ring whose maximal ideal is $(x)$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.2 (tag 09EV), p. 343. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Theorems.hex_68.hex_da.Thm_WeilConjectures_Etale_isLocalRing_adjoinRoot_X_pow_sub_C
import Theorems.hex_7d.hex_69.Thm_WeilConjectures_Etale_isDomain_adjoinRoot_X_pow_sub_C
import Mathlib

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open Polynomial IsLocalRing
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  (π : A) (hπ : Irreducible π) (e : ℕ) (he : 0 < e)
include hπ he

theorem WeilConjectures.Etale.isDiscreteValuationRing_adjoinRoot_X_pow_sub_C :
    letI := isDomain_adjoinRoot_X_pow_sub_C π hπ e he
    letI := isLocalRing_adjoinRoot_X_pow_sub_C π hπ e he
    IsDiscreteValuationRing (AdjoinRoot (X ^ e - C π)) ∧
      maximalIdeal (AdjoinRoot (X ^ e - C π)) = Ideal.span {AdjoinRoot.root (X ^ e - C π)} := by sorry
