-- Prove2me | Theorems.hex_89.hex_f5.Thm_WeilConjectures_TraceFormula_Finiteness_exists_away_radicial_sep
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_away_radicial_sep
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:42.136136+00:00
-- url     : https://prove2.me/theorems/89f5c431-9307-5e06-a6c0-387450d75250
-- title:
--   Generic splitting of a polynomial over a domain into a radicial extension and a separable part
-- statement:
--   Let $A$ be a domain and $f_0\in A[X]$ nonzero. There are $a\ne0$ and a finite extension $B$ of the domain $A[1/a]$, injective and radicial ($b^{p^n}\in A[1/a]$ for $p$ the exponential characteristic), and a monic $g\in B[X]$ coprime to $g'$ with $g^N\in(f_0)$ in $B[X]$ for some $N$.
-- source:
--   Auxiliary lemma of this formalization (commutative algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open Polynomial
universe u

theorem WeilConjectures.TraceFormula.Finiteness.exists_away_radicial_sep {A : Type u} [CommRing A] [IsDomain A] {f₀ : A[X]}
    (hf₀ : f₀ ≠ 0) :
    ∃ (a : A) (_ : a ≠ 0) (B : Type u) (_ : CommRing B) (_ : IsDomain B)
      (_ : Algebra (Localization.Away a) B),
      Module.Finite (Localization.Away a) B ∧
      Function.Injective (algebraMap (Localization.Away a) B) ∧
      (∀ b : B, ∃ n : ℕ, b ^ (ringExpChar A) ^ n ∈ (algebraMap (Localization.Away a) B).range) ∧
      ∃ g : B[X], g.Monic ∧ IsCoprime g (derivative g) ∧ ∃ N : ℕ, g ^ N ∈ Ideal.span
        {f₀.map ((algebraMap (Localization.Away a) B).comp (algebraMap A (Localization.Away a)))} := by sorry
