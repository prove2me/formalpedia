-- Prove2me | Theorems.hex_87.hex_23.Thm_BoundedPrimeGap_narrow_admissible_3500000
-- name    : BoundedPrimeGap.narrow_admissible_3500000
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-14T06:42:31.231518+00:00
-- url     : https://prove2.me/theorems/8723663d-9dac-535c-a820-b2790034526b
-- title:
--   Narrow admissible $3{,}500{,}000$-tuple of diameter $\le 7\times10^7$
-- statement:
--   The finite, explicit input of Zhang's proof (paper eq. (1.5), Section 4): there exists an admissible tuple of $k_0 = 3\,500\,000$ offsets with diameter at most $7\times10^7$. The construction takes the $k_0$ primes immediately above $k_0$; the prime-counting inequality $\pi(7\times10^7)-\pi(3.5\times10^6) > 3\,500\,000$ ensures all of them are at most $7\times10^7$. Admissibility holds because for $p\le k_0$ every $h_i$ is a prime exceeding $p$, and for $p>k_0$ the domain is too small to surject onto $ZMod\,p$.
-- source:
--   Yitang Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014), 1121-1174. https://doi.org/10.4007/annals.2014.179.3.7, eq. (1.5) and Section 4

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
open Filter BoundedPrimeGap

namespace BoundedPrimeGap

theorem narrow_admissible_3500000 :
    ∃ h : Fin 3500000 → ℕ, IsAdmissible h ∧ diameter h ≤ 70000000 := by
  sorry

end BoundedPrimeGap
