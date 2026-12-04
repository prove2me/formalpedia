-- Prove2me | Theorems.hex_7d.hex_a3.Thm_BispelsEtAl2026_theorem_3_9
-- name    : BispelsEtAl2026.theorem_3_9
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T14:39:43.683676+00:00
-- url     : https://prove2.me/theorems/7da3b3c3-cc62-5e84-b017-36cf38ccb72f
-- title:
--   The repdigit 41 (base b, t copies) is a b-repdigit Sierpiński number
-- statement:
--   Let $b\ge2$ with $b\equiv87\pmod{11184810}$ and let $t\ge1$ with $t\equiv59\pmod{120}$. Then $41<b$ and $41_b^{(t)}=41\,(b^t-1)/(b-1)$ is a Sierpiński number; in particular it is a $b$-repdigit Sierpiński number.
--
--   Here the $b$-repinteger $k_b^{(t)}=k\,(b^{\ell t}-1)/(b^\ell-1)$ with $\ell=\lfloor\log_b k\rfloor+1$ is $k$ written $t$ times in base $b$; a Sierpiński (Riesel) number is an odd $k$ with $k\cdot2^n+1$ ($k\cdot2^n-1$) composite for every positive $n$.
-- source:
--   C. Bispels, M. Cohen, J. Harrington, J. Lowrance, K. Pontes, L. Schaumann, T. W. H. Wong, On Sierpinski and Riesel Repdigits and Repintegers, INTEGERS 26 (2026) A12, arXiv:2505.00778v2, https://arxiv.org/abs/2505.00778 p. 6, Theorem 3.9.

import Definitions.hex_ee.hex_d6.Def_BispelsEtAl2026_Defs
import Mathlib.Data.Set.Finite.Basic

open BispelsEtAl2026

namespace BispelsEtAl2026
theorem theorem_3_9 (b t : ℕ) (hb : 2 ≤ b) (hbM : b % 11184810 = 87) (ht0 : 0 < t)
    (ht : t % 120 = 59) : 41 < b ∧ IsSierpinski (repinteger b 41 t) := by sorry
end BispelsEtAl2026
