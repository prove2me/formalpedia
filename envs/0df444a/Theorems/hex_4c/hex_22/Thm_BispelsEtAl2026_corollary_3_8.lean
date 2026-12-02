-- Prove2me | Theorems.hex_4c.hex_22.Thm_BispelsEtAl2026_corollary_3_8
-- name    : BispelsEtAl2026.corollary_3_8
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T14:39:35.366772+00:00
-- url     : https://prove2.me/theorems/4c22a195-8b99-5d59-8680-64a651354de3
-- title:
--   Infinitely many $b$-repdigit Riesel numbers for $b>509203$
-- statement:
--   For every integer $b>509203$, the set of numbers $N$ that are $b$-repdigits ($N=d_b^{(t)}$, $0<d<b$, $t\ge1$) and Riesel numbers is infinite.
--
--   Here the $b$-repinteger $k_b^{(t)}=k\,(b^{\ell t}-1)/(b^\ell-1)$ with $\ell=\lfloor\log_b k\rfloor+1$ is $k$ written $t$ times in base $b$; a Sierpiński (Riesel) number is an odd $k$ with $k\cdot2^n+1$ ($k\cdot2^n-1$) composite for every positive $n$.
-- source:
--   C. Bispels, M. Cohen, J. Harrington, J. Lowrance, K. Pontes, L. Schaumann, T. W. H. Wong, On Sierpinski and Riesel Repdigits and Repintegers, INTEGERS 26 (2026) A12, arXiv:2505.00778v2, https://arxiv.org/abs/2505.00778 p. 6, Corollary 3.8.

import Definitions.hex_ee.hex_d6.Def_BispelsEtAl2026_Defs
import Mathlib.Data.Set.Finite.Basic

open BispelsEtAl2026

namespace BispelsEtAl2026
theorem corollary_3_8 (b : ℕ) (hb : 509203 < b) :
    {N : ℕ | ∃ d t : ℕ, 0 < d ∧ d < b ∧ 0 < t ∧ N = repinteger b d t ∧ IsRiesel N}.Infinite := by
  sorry
end BispelsEtAl2026
