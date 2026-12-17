-- Prove2me | Theorems.hex_be.hex_c8.Thm_Erdos4_GPY_singularSeriesUpTo_pos
-- name    : Erdos4.GPY.singularSeriesUpTo_pos
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T10:31:04.511502+00:00
-- url     : https://prove2.me/theorems/bec802b8-bdf5-51c1-ac83-9b8b34aec81e
-- title:
--   Strict positivity of Maynard’s full cutoff singular product
-- statement:
--   Let $k>0$, let $m$ be even, let $2k\le w$, and let $h_i=r_iP_w$, where $P_w$ is the product of all primes at most $w$. Define $\omega_{m,q}(p)$ by Maynard's equation (5.1), and set
--
--   $$
--   \mathfrak S_{m,q}(y)=\prod_{p\le y}
--    \left(1-\frac{\omega_{m,q}(p)}p\right)\left(1-\frac1p\right)^{-2k}.
--   $$
--
--   Then $\mathfrak S_{m,q}(y)>0$ for every real cutoff $y$, natural parameter $q$, and tuple $r$ of natural numbers.
--
--   This establishes nonvanishing of the finite singular product required for Maynard's multiplicative normalization in Section 5. It does not assert the asymptotic evaluation in Lemma 6.
--
--   **Formalization Note** The statement allows arbitrary natural $q$ and shifts $r_i$; the eventual application specializes $q$ to a prime. The hypothesis $2k\le w$ covers the large-prime part of the product.
-- source:
--   James Maynard, Large gaps between primes, https://arxiv.org/pdf/1408.5110v2, Section 4 and the nonvanishing statement after equation (5.2)

import Definitions.hex_e0.hex_9a.Def_Erdos4GPYCore

namespace Erdos4.GPY

open scoped BigOperators

variable {k : ℕ}

theorem singularSeriesUpTo_pos {m q w : ℕ} {y : ℝ} {r : Fin k → ℕ}
    (hk : 0 < k) (hm : Even m) (hkw : 2 * k ≤ w) :
    0 < singularSeriesUpTo y m q (scaledShifts (primorial w) r) := by
  sorry
