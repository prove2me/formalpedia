-- Prove2me | Theorems.hex_65.hex_38.Thm_PhotonicLXEB_proposition_7
-- name    : PhotonicLXEB.proposition_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:17:18.966486+00:00
-- url     : https://prove2.me/theorems/653865c9-b8a0-5897-bfd7-1c441c11220c
-- title:
--   Proposition 7: $\mathrm{AC}_{\mathrm{GBS}}(m,n,m)=\Omega(\sqrt{nm/(m+n)})$ and $O(\sqrt{n(m+n)/m})$
-- statement:
--   There are absolute constants $c,C>0$ such that for all $m\ge2$, all even $n=2N\ge2$ and every squeezing $r>0$,
--   $$c\sqrt{\frac{nm}{m+n}}\le\mathrm{AC}_{\mathrm{GBS}}(m,n,m)\le C\sqrt{\frac{n(m+n)}m}.$$
--
--   Differences from the source:
--   - reading: AC_GBS(m, n, m) = Ω(√(nm/(m+n))) and = O(√(n(m+n)/m)), asymptotic notation → ∃ c > 0, ∃ C > 0, ∀ m ≥ 2, ∀ n = 2N ≥ 2, ∀ r > 0: c·√(nm/(m+n)) ≤ AC_GBS ≤ C·√(n(m+n)/m); reason: the proof derives (101) from Proposition 13 on m ≥ 2; n = 0 is not part of the asymptotic statement (the O-bound is 0 there while AC_GBS(m, 0, m) = 1); e.g. c = √(2π)/4, C = √(2π) follow from (D106)
--   - reading: squeezing parameter left implicit → every common squeezing r > 0; reason: AC_GBS does not depend on r
-- source:
--   arXiv:2604.15258v2, Proposition 7, p. 22

import Mathlib
import Definitions.hex_cc.hex_bf.Def_PhotonicLXEB_gbs

namespace PhotonicLXEB

/-- **Proposition 7**, Kolarovszki, Kaposi, Zimborás, Oszmaniec, arXiv:2604.15258v2,
Proposition 7, Eq. (101), p. 22. If the number of uniform squeezing sources equals the number of
modes `m`, then `AC_GBS(m, n, m) = Ω(√(nm/(m + n)))` and `AC_GBS(m, n, m) = O(√(n(m + n)/m))`,
read as two-sided bounds with absolute constants on the domain of the proof (Proposition 13):
`m ≥ 2`, `n = 2N ≥ 2`, every squeezing `r > 0`. -/
theorem proposition_7 :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ m N : ℕ, 2 ≤ m → 1 ≤ N → ∀ r : ℝ, 0 < r →
      c * Real.sqrt ((2 * N : ℝ) * m / ((m : ℝ) + 2 * N)) ≤ acGBS m N m r ∧
        acGBS m N m r ≤ C * Real.sqrt ((2 * N : ℝ) * ((m : ℝ) + 2 * N) / m) := by sorry

end PhotonicLXEB
