-- Prove2me | Theorems.hex_6b.hex_50.Thm_WeilConjectures_Etale_mem_span_of_isIntegral_mul_eq
-- name    : WeilConjectures.Etale.mem_span_of_isIntegral_mul_eq
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:58.777334+00:00
-- url     : https://prove2.me/theorems/6b503dbd-6c84-5e6c-b48f-7ebdde218c00
-- title:
--   A flat normal algebra is integrally closed in its localizations
-- statement:
--   Let $R$ be a domain, $S$ flat over $R$ with localizations at maximal ideals integrally closed domains, $M\subseteq R$ consisting of nonzerodivisors and $T=M^{-1}S$. If $x\in T$ is integral over $R$ and $x\cdot r=s$ with $r\in R$, $s\in S$, then $s\in rS$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.3 (tag 09EQ), proof, p. 344. Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Remark 116.1 (tag 09EM) and Lemma 116.4 (tag 0BRM), p. 342–344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false

theorem WeilConjectures.Etale.mem_span_of_isIntegral_mul_eq
    {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S] [Module.Flat R S]
    (hnorm : ∀ (Q : Ideal S) [Q.IsMaximal],
      IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q))
    (r : R) (s : S)
    {T : Type*} [CommRing T] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (M : Submonoid R) (hM : M ≤ nonZeroDivisors R)
    [IsLocalization (Algebra.algebraMapSubmonoid S M) T]
    (x : T) (hx : x * algebraMap R T r = algebraMap S T s) (hint : IsIntegral R x) :
    s ∈ Ideal.span {algebraMap R S r} := by sorry
