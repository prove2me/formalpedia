-- Prove2me | Theorems.hex_ac.hex_b1.Thm_WeilConjectures_Etale_exists_eq_of_isIntegral_away
-- name    : WeilConjectures.Etale.exists_eq_of_isIntegral_away
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:05.423322+00:00
-- url     : https://prove2.me/theorems/acb1f83b-a118-5e26-9d90-9ce5b0709aed
-- title:
--   Integral elements of a localization of a flat normal algebra
-- statement:
--   Let $R$ be a domain, $S$ a flat $R$-algebra whose localizations at maximal ideals are integrally closed domains, $p\neq0$ in $R$ with image $q$, and $T=S[1/q]$. Every $x\in T$ integral over $R$ comes from $S$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Remark 116.1 (tag 09EM) and Lemma 116.4 (tag 0BRM), p. 342–344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open Polynomial TensorProduct IsLocalRing

theorem WeilConjectures.Etale.exists_eq_of_isIntegral_away {R S T : Type*} [CommRing R] [IsDomain R] [CommRing S]
    [Algebra R S] [Module.Flat R S]
    (hnorm : ∀ (Q : Ideal S) [Q.IsMaximal],
      IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q))
    (p : R) (hp0 : p ≠ 0) (q : S) (hq : algebraMap R S p = q)
    [CommRing T] [Algebra S T] [Algebra R T] [IsScalarTower R S T] [IsLocalization.Away q T]
    (x : T) (hx : IsIntegral R x) : ∃ s : S, algebraMap S T s = x := by sorry
