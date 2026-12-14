-- Prove2me | Theorems.hex_6a.hex_b6.Thm_BoundedPrimeGap_zhangLemma2_O2_dirichlet_identity
-- name    : BoundedPrimeGap.zhangLemma2_O2_dirichlet_identity
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-14T10:41:23.904957+00:00
-- url     : https://prove2.me/theorems/6ab66571-b746-5eec-a2b8-61b6595d76f7
-- title:
--   Zhang Lemma 2 (L2-DS): Dirichlet-series identity
-- statement:
--   Zhang (2014), §3 Lemma 2, equation (L2-DS): for a positive squarefree modulus $d$ and $\operatorname{Re}s>1$,
--   $$
--   \sum_{(r,d)=1}\frac{\mu(r)\varphi_1(r)}{r^{1+s}}
--   =\vartheta_1(d,s)\,G_1(s)\,\zeta(1+s)^{-k_0}.
--   $$
--   The finite truncation $G_1(y,s)$ is used in Lean, so the identity is stated as $y\to\infty$. The hypothesis $d\ne0$ excludes the degenerate modulus; the half-plane $\operatorname{Re}s>1$ is the absolute-convergence range of the coefficients $|\mu(r)\varphi_1(r)|\le r$.
--
--   Matches Zhang (2014), §3 Lemma 2, (L2-DS).
-- source:
--   Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014)

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
import Definitions.hex_32.hex_d2.Def_ZhangLemma2Contour
open Filter
open Topology

namespace BoundedPrimeGap

theorem zhangLemma2_O2_dirichlet_identity {k : ℕ} (h : Fin k → ℕ) (d : ℕ) (hd : d ≠ 0)
    (s : ℂ) (hs : 1 < s.re) :
    Tendsto
      (fun y : ℕ =>
        zhangTheta1Local h d s * zhangG1Truncated h y s *
          ((riemannZeta (1 + s)) ^ (-(zhangK : ℤ))))
      atTop
      (𝓝 (LSeries (zhangA1Series h d) (1 + s))) := by
  sorry

end BoundedPrimeGap
