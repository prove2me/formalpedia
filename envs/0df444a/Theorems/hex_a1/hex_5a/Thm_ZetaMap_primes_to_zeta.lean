-- Prove2me | Theorems.hex_a1.hex_5a.Thm_ZetaMap_primes_to_zeta
-- name    : ZetaMap.primes_to_zeta
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T03:41:34.60264+00:00
-- url     : https://prove2.me/theorems/a15afce9-9383-5123-b296-e2f9c7e9bd07
-- title:
--   Prime powers and the logarithmic derivative of zeta
-- statement:
--   For $\operatorname{Re}s>1$: $\sum_{n\ge1}\Lambda(n)\,n^{-s}=-\zeta'(s)/\zeta(s)$, where $\Lambda(p^k)=\log p$ for prime powers and $\Lambda(n)=0$ otherwise.
-- source:
--   mfala22ss, The decimal sieve through the zeta function (note, 2026); general versions in Mathlib (Mathlib/NumberTheory/LSeries, EulerProduct, DirichletCharacter); Mathlib `LSeries_vonMangoldt_eq_deriv_riemannZeta_div`

import Mathlib

open Complex DirichletCharacter ArithmeticFunction

namespace ZetaMap
theorem primes_to_zeta {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (Λ n : ℂ)) s = - deriv riemannZeta s / riemannZeta s := by sorry
end ZetaMap
