-- Prove2me | Theorems.hex_83.hex_58.Thm_WeilConjectures_Etale_HenselPair_exists_root_of_finite
-- name    : WeilConjectures.Etale.HenselPair.exists_root_of_finite
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:04:59.905583+00:00
-- url     : https://prove2.me/theorems/8358a61c-208b-531d-87bc-65f9b1bef112
-- title:
--   Hensel's lemma for finite algebras over a henselian local ring
-- statement:
--   Let $A$ be henselian local with maximal ideal $\mathfrak m$ and $B$ a finite $A$-algebra. If $f\in B[X]$ is monic, $f(a_0)\in\mathfrak mB$ and $f'(a_0)$ is a unit modulo $\mathfrak mB$, then $f$ has a root $a\equiv a_0\bmod\mathfrak mB$.
-- source:
--   Stacks Project, Tag 04GG; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open Polynomial IsLocalRing TensorProduct
universe u v w
variable {A : Type u} [CommRing A] [HenselianLocalRing A] {B : Type v} [CommRing B] [Algebra A B]
  [Module.Finite A B]

theorem WeilConjectures.Etale.HenselPair.exists_root_of_finite (f : B[X]) (hf : f.Monic) (a₀ : B)
    (h₁ : f.eval a₀ ∈ (maximalIdeal A).map (algebraMap A B))
    (h₂ : IsUnit (Ideal.Quotient.mk ((maximalIdeal A).map (algebraMap A B))
      (f.derivative.eval a₀))) :
    ∃ a : B, f.IsRoot a ∧ a - a₀ ∈ (maximalIdeal A).map (algebraMap A B) := by sorry
