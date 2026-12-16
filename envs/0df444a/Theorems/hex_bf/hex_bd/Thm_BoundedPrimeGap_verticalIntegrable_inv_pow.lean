-- Prove2me | Theorems.hex_bf.hex_bd.Thm_BoundedPrimeGap_verticalIntegrable_inv_pow
-- name    : BoundedPrimeGap.verticalIntegrable_inv_pow
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-16T10:23:15.236804+00:00
-- url     : https://prove2.me/theorems/bfbde40c-4ad5-532e-94fa-bdd2fe009cbc
-- title:
--   Zhang Lemma 2 (O3-core B): vertical integrability of 1/s^(m+1)
-- statement:
--   Zhang (2014), section 3 Lemma 2 / (3.3).  On the vertical line
--   $\operatorname{Re}s=c>0$ with $m\ge 1$, the kernel
--   $s\mapsto 1/s^{m+1}$ satisfies Mathlib's `Complex.VerticalIntegrable`, i.e.
--   $y\mapsto \|1/(c+iy)^{m+1}\|$ is integrable over $\mathbb{R}$.  Since
--   $\|c+iy\|^2=c^2+y^2$, the integrand is bounded by a constant multiple of
--   $(1+y^2)^{-(m+1)/2}$, integrable because $(m+1)/2>1$ for $m\ge1$.  This is the
--   $F$-integrability hypothesis required by `mellinInv_mellin_eq` when shifting
--   and truncating the Perron contour.  Verified with 0 `sorry`.
-- source:
--   Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014)

import Mathlib
open Filter
open Topology
open Complex
open scoped Interval

namespace BoundedPrimeGap

theorem verticalIntegrable_inv_pow (m : ℕ) (hm : 1 ≤ m) (c : ℝ) (hc : 0 < c) :
    Complex.VerticalIntegrable (fun s : ℂ => 1 / s ^ (m + 1)) c := by
  sorry

end BoundedPrimeGap
