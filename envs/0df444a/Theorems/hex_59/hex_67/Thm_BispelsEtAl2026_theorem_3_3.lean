-- Prove2me | Theorems.hex_59.hex_67.Thm_BispelsEtAl2026_theorem_3_3
-- name    : BispelsEtAl2026.theorem_3_3
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T14:40:42.911551+00:00
-- url     : https://prove2.me/theorems/59678c8e-9660-5f4d-be5c-9356ee7b2800
-- title:
--   Repinteger Sierpiński numbers in every base
-- statement:
--   Let $k$ be a Sierpiński number arising from the covering system method. Then for every integer $b\ge2$ there are infinitely many positive integers $t$ such that the $b$-repinteger $k_b^{(t)}$ is a Sierpiński number.
--
--   The **covering system method** consists of a covering system $\{r_j \bmod m_j\}$ of the integers, distinct primes $p_j\mid2^{m_j}-1$, and congruences $p_j\mid k\cdot2^{r_j}+1$ (Sierpiński) or $p_j\mid k\cdot2^{r_j}-1$ (Riesel).
--
--   Here the $b$-repinteger $k_b^{(t)}=k\,(b^{\ell t}-1)/(b^\ell-1)$ with $\ell=\lfloor\log_b k\rfloor+1$ is $k$ written $t$ times in base $b$; a Sierpiński (Riesel) number is an odd $k$ with $k\cdot2^n+1$ ($k\cdot2^n-1$) composite for every positive $n$.
-- source:
--   C. Bispels, M. Cohen, J. Harrington, J. Lowrance, K. Pontes, L. Schaumann, T. W. H. Wong, On Sierpinski and Riesel Repdigits and Repintegers, INTEGERS 26 (2026) A12, arXiv:2505.00778v2, https://arxiv.org/abs/2505.00778 p. 5, Theorem 3.3 (proof pp. 5).

import Definitions.hex_ee.hex_d6.Def_BispelsEtAl2026_Defs
import Mathlib.Data.Set.Finite.Basic

open BispelsEtAl2026

namespace BispelsEtAl2026
theorem theorem_3_3 (k : ℕ) (C : List (ℕ × ℕ × ℕ))
    (hC : SierpinskiCoveringMethod k C) (hk : IsSierpinski k) (b : ℕ) (hb : 2 ≤ b) :
    {t : ℕ | 0 < t ∧ IsSierpinski (repinteger b k t)}.Infinite := by sorry
end BispelsEtAl2026
