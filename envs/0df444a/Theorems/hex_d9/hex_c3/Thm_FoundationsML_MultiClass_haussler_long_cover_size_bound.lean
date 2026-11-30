-- Prove2me | Theorems.hex_d9.hex_c3.Thm_FoundationsML_MultiClass_haussler_long_cover_size_bound
-- name    : FoundationsML.MultiClass.haussler_long_cover_size_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:56:22.818191+00:00
-- url     : https://prove2.me/theorems/d9c30985-f21b-5936-81ee-179760f41579
-- title:
--   $\sum_{i\le d}\binom mi\theta^{-i}\le(em/(\theta d))^d$ (Haussler–Long Lemma 13 bound)
-- statement:
--   This is the counting inequality from Haussler and Long (1995, Lemma 13) that Schapire and Singer use in Appendix B of *Improved boosting algorithms using confidence-rated predictions*, Machine Learning 37(3), 1999. In the proof of Theorem 8 it bounds the size of a $\theta$-cover of a class of $[-1,1]$-valued weak hypotheses with pseudodimension $d$.
--
--   **Statement.** Let $m$ and $d$ be integers with $1\le d\le m$, and let $0<\theta\le1$. Then
--   $$
--   \sum_{i=0}^{d}\binom{m}{i}\Big(\frac1\theta\Big)^{i}\le\Big(\frac{em}{\theta d}\Big)^{d}.
--   $$
--
--   In the source the middle term reads $\binom mi\lfloor1/\theta\rfloor^i$. Since $\lfloor1/\theta\rfloor\le1/\theta$, the form above, with $1/\theta$ in place of its floor, is stronger. Together with Haussler–Long's bound $\mathcal N(\mathcal H,\theta,0,m)\le\sum_{i\le d}\binom mi\lfloor1/\theta\rfloor^i$, it shows that a class of pseudodimension $d$ has a $\theta$-cover on any $m$ points of size at most $(em/(\theta d))^d$ (Eq. (B.2)). For $\theta=1$ it reduces to the Sauer–Shelah estimate $\sum_{i\le d}\binom mi\le(em/d)^d$.
-- source:
--   Schapire, Singer, Improved boosting algorithms using confidence-rated predictions, Machine Learning 37(3):297-336, 1999 (https://link.springer.com/article/10.1023/A:1007614523901), p. 38, Appendix B, proof of Theorem 8, display before Eq. (B.2) (citing Haussler and Long 1995, Lemma 13); floor of 1/theta replaced by 1/theta (stronger)

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem haussler_long_cover_size_bound (m d : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∑ i ∈ range (d + 1), (m.choose i : ℝ) * (1 / θ) ^ i ≤
      (Real.exp 1 * m / (θ * d)) ^ d := by sorry

end FoundationsML.MultiClass
