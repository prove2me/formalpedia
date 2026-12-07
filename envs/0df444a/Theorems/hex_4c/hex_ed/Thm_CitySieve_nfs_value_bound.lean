-- Prove2me | Theorems.hex_4c.hex_ed.Thm_CitySieve_nfs_value_bound
-- name    : CitySieve.nfs_value_bound
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-05T02:31:37.687857+00:00
-- url     : https://prove2.me/theorems/4ceda6b0-6bf4-5665-99a0-74f8bc73ef77
-- title:
--   Base-$m$ sieve values: $F(m,1)=n$ and $|(a-bm)F(a,b)|\le 2(d+1)m^2U^{d+1}$
-- statement:
--   For naturals $n,m,d,U$ with $m\ge2$ and $n<m^{d+1}$: $F(m,1)=n$, and every $(a,b)$ with $|a|\le U$, $1\le b\le U$ satisfies $|(a-bm)F(a,b)|\le2(d+1)m^2U^{d+1}$.
-- source:
--   Buhler–Lenstra–Pomerance, Factoring integers with the number field sieve, LNM 1554 (1993), https://doi.org/10.1007/BFb0091534; Dixon, Math. Comp. 36 (1981), https://doi.org/10.1090/S0025-5718-1981-0595059-1; Pomerance, EUROCRYPT 1984, https://doi.org/10.1007/3-540-39757-4_17; BLP93 §3 (polynomial selection) and §11 (size of the numbers to be sieved)

import Definitions.hex_b8.hex_62.Def_CitySieve

namespace CitySieve

/-- **Size of the sieve values.** For `m ≥ 2` and `n < m^(d+1)`, the homogenized base-`m`
polynomial satisfies `F(m, 1) = n`, and for `(a, b)` in the sieve region `[-U, U] × [1, U]`,
`|(a - bm) F(a, b)| ≤ 2 (d+1) m² U^(d+1)`. -/
theorem nfs_value_bound (n m d U : ℕ) (hm : 2 ≤ m) (hn : n < m ^ (d + 1)) :
    normF n m d m 1 = n ∧
      ∀ ab ∈ region U, |(ab.1 - ab.2 * m) * normF n m d ab.1 ab.2| ≤ Xbound m d U := by sorry

end CitySieve
