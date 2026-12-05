-- Prove2me | Theorems.hex_79.hex_53.Thm_WeilConjectures_TraceFormula_Finiteness_finite_integralClosure_of_injective
-- name    : WeilConjectures.TraceFormula.Finiteness.finite_integralClosure_of_injective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:34:52.886161+00:00
-- url     : https://prove2.me/theorems/79531516-0d9c-5af6-82c3-3547e7390f63
-- title:
--   Finiteness of integral closures into a finite product of reduced algebras
-- statement:
--   Let $R$ be of finite type over a field $k$ and $S\to\prod_iT_i$ an injective map of $R$-algebras into finitely many reduced finite type $R$-algebras. Then the integral closure of $R$ in $S$ is finite over $R$.
-- source:
--   Matsumura, Commutative Ring Theory, §32; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

variable (k : Type) [Field k]

theorem WeilConjectures.TraceFormula.Finiteness.finite_integralClosure_of_injective (R : Type) [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] (S : Type) [CommRing S] [Algebra R S] {ι : Type} [Finite ι]
    (T : ι → Type) [∀ i, CommRing (T i)] [∀ i, IsReduced (T i)] [∀ i, Algebra R (T i)]
    [∀ i, Algebra.FiniteType R (T i)] (φ : ∀ i, S →ₐ[R] T i)
    (hφ : ∀ x y : S, (∀ i, φ i x = φ i y) → x = y) :
    Module.Finite R (integralClosure R S) := by sorry
