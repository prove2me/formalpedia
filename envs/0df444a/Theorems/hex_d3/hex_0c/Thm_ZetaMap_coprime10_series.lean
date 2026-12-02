-- Prove2me | Theorems.hex_d3.hex_0c.Thm_ZetaMap_coprime10_series
-- name    : ZetaMap.coprime10_series
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T03:40:50.094509+00:00
-- url     : https://prove2.me/theorems/d30c1089-57aa-5431-bca1-f0f64e35894d
-- title:
--   The sieve removes the Euler factors at 2 and 5
-- statement:
--   For $\operatorname{Re}s>1$: $\sum_{n\ge1,\ \gcd(n,10)=1}n^{-s}=(1-2^{-s})(1-5^{-s})\,\zeta(s)$.
-- source:
--   mfala22ss, The decimal sieve through the zeta function (note, 2026); general versions in Mathlib (Mathlib/NumberTheory/LSeries, EulerProduct, DirichletCharacter); Mathlib `LFunctionTrivChar_eq_mul_riemannZeta`, `LFunction_eq_LSeries`

import Mathlib

open Complex DirichletCharacter ArithmeticFunction

namespace ZetaMap
theorem coprime10_series {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => if n.Coprime 10 then 1 else 0) s =
      (1 - (2 : ℂ) ^ (-s)) * (1 - (5 : ℂ) ^ (-s)) * riemannZeta s := by sorry
end ZetaMap
