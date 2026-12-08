-- Prove2me | Theorems.hex_aa.hex_aa.Thm_PhotonicLXEB_proposition_13
-- name    : PhotonicLXEB.proposition_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:17:30.670484+00:00
-- url     : https://prove2.me/theorems/aaaa7a49-4bde-55c2-862c-5e2e43cf937d
-- title:
--   Proposition 13: explicit two-sided bounds on $\mathrm{AC}_{\mathrm{GBS}}(m,n,m)$
-- statement:
--   Let $d=m\ge2$, $n=2N$ and $r>0$. Then
--   $$\sqrt{\frac{\pi n}2}\,\frac{m-1}{\sqrt{m(m+n-1)}}\le\mathrm{AC}_{\mathrm{GBS}}(m,n,m)\le\sqrt{\frac{\pi(n+2)(m+n)}{2(m-1)}}.\qquad(\mathrm{D106})$$
--   The "Consequently" (D107) is Proposition 7, a separate item.
--
--   Differences from the source:
--   - reading: n (photon number) without parity → n = 2N; reason: Gaussian Boson Sampling has no odd photon-number sectors (Sec. VI C), and the proof sets n = 2N
--   - reading: squeezing parameter left implicit → every common squeezing r > 0; reason: AC_GBS does not depend on r (Proposition 5)
-- source:
--   arXiv:2604.15258v2, Proposition 13, p. 46

import Mathlib
import Definitions.hex_cc.hex_bf.Def_PhotonicLXEB_gbs

namespace PhotonicLXEB

/-- **Proposition 13**, Kolarovszki, Kaposi, Zimborás, Oszmaniec, arXiv:2604.15258v2,
Proposition 13, Eq. (D106), p. 46. Let `d = m ≥ 2` and `n = 2N`. For every common squeezing `r > 0`,
`√(πn/2) (m − 1)/√(m(m + n − 1)) ≤ AC_GBS(m, n, m) ≤ √(π(n + 2)(m + n)/(2(m − 1)))`. -/
theorem proposition_13 (m N : ℕ) (r : ℝ) (hm : 2 ≤ m) (hr : 0 < r) :
    Real.sqrt (Real.pi * (2 * N : ℝ) / 2) * ((m : ℝ) - 1) /
        Real.sqrt ((m : ℝ) * ((m : ℝ) + 2 * N - 1)) ≤ acGBS m N m r ∧
      acGBS m N m r ≤
        Real.sqrt (Real.pi * ((2 * N : ℝ) + 2) * ((m : ℝ) + 2 * N) / (2 * ((m : ℝ) - 1))) := by sorry

end PhotonicLXEB
