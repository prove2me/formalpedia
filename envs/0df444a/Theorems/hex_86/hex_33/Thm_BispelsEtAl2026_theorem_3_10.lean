-- Prove2me | Theorems.hex_86.hex_33.Thm_BispelsEtAl2026_theorem_3_10
-- name    : BispelsEtAl2026.theorem_3_10
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T14:39:59.087944+00:00
-- url     : https://prove2.me/theorems/863340ae-e01a-569c-b2ed-9f06a14f2028
-- title:
--   The repdigit 101 (base b, t copies) is a b-repdigit Riesel number
-- statement:
--   Let $b\ge2$ with $b\equiv180\pmod{11184810}$ and let $t\ge1$ with $t\equiv171\pmod{240}$. Then $101<b$ and $101_b^{(t)}$ is a Riesel number; in particular a $b$-repdigit Riesel number.
--
--   Here the $b$-repinteger $k_b^{(t)}=k\,(b^{\ell t}-1)/(b^\ell-1)$ with $\ell=\lfloor\log_b k\rfloor+1$ is $k$ written $t$ times in base $b$; a Sierpiński (Riesel) number is an odd $k$ with $k\cdot2^n+1$ ($k\cdot2^n-1$) composite for every positive $n$.
-- source:
--   C. Bispels, M. Cohen, J. Harrington, J. Lowrance, K. Pontes, L. Schaumann, T. W. H. Wong, On Sierpinski and Riesel Repdigits and Repintegers, INTEGERS 26 (2026) A12, arXiv:2505.00778v2, https://arxiv.org/abs/2505.00778 p. 6, Theorem 3.10.

import Definitions.hex_ee.hex_d6.Def_BispelsEtAl2026_Defs
import Mathlib.Data.Set.Finite.Basic

open BispelsEtAl2026

namespace BispelsEtAl2026
theorem theorem_3_10 (b t : ℕ) (hb : 2 ≤ b) (hbM : b % 11184810 = 180) (ht0 : 0 < t)
    (ht : t % 240 = 171) : 101 < b ∧ IsRiesel (repinteger b 101 t) := by sorry
end BispelsEtAl2026
