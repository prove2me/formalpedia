-- Prove2me | Theorems.hex_ba.hex_7d.Thm_BispelsEtAl2026_theorem_3_6
-- name    : BispelsEtAl2026.theorem_3_6
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T14:39:17.019348+00:00
-- url     : https://prove2.me/theorems/ba7db770-e253-53c2-b228-5cd095732e0e
-- title:
--   The repdigit 18107 (base 2, t copies) is a Riesel number for t ≡ 31 mod 56
-- statement:
--   For every $t$ with $t\equiv31\pmod{56}$, the $2$-repinteger $18107_2^{(t)}$ is a Riesel number.
--
--   Here the $b$-repinteger $k_b^{(t)}=k\,(b^{\ell t}-1)/(b^\ell-1)$ with $\ell=\lfloor\log_b k\rfloor+1$ is $k$ written $t$ times in base $b$; a Sierpiński (Riesel) number is an odd $k$ with $k\cdot2^n+1$ ($k\cdot2^n-1$) composite for every positive $n$.
-- source:
--   C. Bispels, M. Cohen, J. Harrington, J. Lowrance, K. Pontes, L. Schaumann, T. W. H. Wong, On Sierpinski and Riesel Repdigits and Repintegers, INTEGERS 26 (2026) A12, arXiv:2505.00778v2, https://arxiv.org/abs/2505.00778 p. 5, Theorem 3.6.

import Definitions.hex_ee.hex_d6.Def_BispelsEtAl2026_Defs
import Mathlib.Data.Set.Finite.Basic

open BispelsEtAl2026

namespace BispelsEtAl2026
theorem theorem_3_6 (t : ℕ) (ht : t % 56 = 31) :
    IsRiesel (repinteger 2 18107 t) := by sorry
end BispelsEtAl2026
