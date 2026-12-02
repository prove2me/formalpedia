-- Prove2me | Theorems.hex_63.hex_ef.Thm_LL_SPLIT_jutila_meansq1129_leaf_jutila_graham_lemma4_upper1129
-- name    : LL_SPLIT_jutila_meansq1129.leaf_jutila_graham_lemma4_upper1129
-- status  : Open
-- author  : @sthubbar
-- created : 2026-12-01T21:28:53.222542+00:00
-- url     : https://prove2.me/theorems/63efe0d9-6ac7-5faa-935a-c359a2aaf7e4
-- title:
--   Graham's Lemma: mean square of $a(n)$ is $\ll m(1/\ell+1/\ell^2)$
-- statement:
--   There is a constant $C\ge0$ such that for all real $1<z_1<z_2$ and every natural number $m$, $\sum_{n=2}^{m}a(n)^2\le C\,m\,\bigl(1/\ell+1/\ell^2\bigr)$, where $\ell=\log(z_2/z_1)$ and $a(n)=\sum_{d\mid n}\lambda_d$ with the Barban and Vehov weights $\lambda_d$.
-- source:
--   S. Graham, An asymptotic estimate related to Selberg's sieve, J. Number Theory 10 (1978), 83-94, https://doi.org/10.1016/0022-314X(78)90010-5; quoted as Lemma 4 on page 49 of M. Jutila, On Linnik's constant, Math. Scand. 41 (1977), 45-62, https://doi.org/10.7146/math.scand.a-11701

import Mathlib
import Definitions.hex_fc.hex_95.Def_LL_SPLIT_jutila_meansq1129_jutLam1129
import Definitions.hex_34.hex_fe.Def_LL_SPLIT_jutila_meansq1129_jutA1129

open Finset Real

namespace LL_SPLIT_jutila_meansq1129
theorem leaf_jutila_graham_lemma4_upper1129 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z₁ z₂ : ℝ, 1 < z₁ → z₁ < z₂ → ∀ m : ℕ,
      ∑ n ∈ Finset.Icc 2 m, jutA1129 z₁ z₂ n ^ 2 ≤
        C * m * (1 / Real.log (z₂ / z₁) + 1 / Real.log (z₂ / z₁) ^ 2) := by sorry
end LL_SPLIT_jutila_meansq1129
