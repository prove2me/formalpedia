-- Prove2me | Theorems.hex_5a.hex_98.Thm_WeilConjectures_Etale_exists_C_mul_mem_of_map_mem_span
-- name    : WeilConjectures.Etale.exists_C_mul_mem_of_map_mem_span
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:59.415452+00:00
-- url     : https://prove2.me/theorems/5a988658-0729-578d-863c-057ede03a0bc
-- title:
--   Lifting divisibility from $\kappa(\mathfrak p)[X]$
-- statement:
--   Let $\mathfrak p$ be a prime of $R$ and $f,g\in R[X]$ with $\bar f\in(\bar g)$ in $\kappa(\mathfrak p)[X]$. There is $s\notin\mathfrak p$ with $sf\in\mathfrak pR[X]+(g)$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial
variable {R : Type} [CommRing R]

theorem WeilConjectures.Etale.exists_C_mul_mem_of_map_mem_span (p : Ideal R) [p.IsPrime] (g f : R[X])
    (hf : f.map (algebraMap R p.ResidueField) ∈
      Ideal.span {g.map (algebraMap R p.ResidueField)}) :
    ∃ s : R, s ∉ p ∧ C s * f ∈ p.map C ⊔ Ideal.span {g} := by sorry
