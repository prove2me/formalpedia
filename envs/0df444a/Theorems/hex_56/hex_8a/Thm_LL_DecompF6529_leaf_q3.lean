-- Prove2me | Theorems.hex_56.hex_8a.Thm_LL_DecompF6529_leaf_q3
-- name    : LL_DecompF6529.leaf_q3
-- status  : Open
-- author  : @sthubbar
-- created : 2026-12-12T13:02:26.958286+00:00
-- url     : https://prove2.me/theorems/568a23db-ad65-5d87-b158-75e790ecc172
-- title:
--   Zeros of $L(s,\chi)$, $\chi$ primitive modulo $3$, satisfy $\log(3(|\gamma|+2)/2\pi)>1.567$
-- statement:
--   Let $\chi$ be a primitive Dirichlet character modulo $3$ and let $\rho$ be a zero of $L(s,\chi)$ with $0<\operatorname{Re}\rho<1$. Then $1.567<\log\big(3(|\operatorname{Im}\rho|+2)/(2\pi)\big)$, with the natural logarithm.
-- source:
--   M. A. Bennett, G. Martin, K. O'Bryant, A. Rechnitzer, Counting zeros of Dirichlet L-functions, Math. Comp. 90, 2021, Lemma 6.1 b, conductor 3

import Mathlib

open Complex Set

namespace LL_DecompF6529
theorem leaf_q3 (χ : DirichletCharacter ℂ 3) (hχ : χ.IsPrimitive) {ρ : ℂ}
    (hz : DirichletCharacter.LFunction χ ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    1.567 < Real.log ((3 : ℝ) * (|ρ.im| + 2) / (2 * Real.pi)) := by sorry
end LL_DecompF6529
