-- Prove2me | Theorems.hex_b6.hex_74.Thm_ElliottHalberstam_siegelWalfisz_of_char
-- name    : ElliottHalberstam.siegelWalfisz_of_char
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:08:20.210524+00:00
-- url     : https://prove2.me/theorems/b67466a5-8505-5490-b2a9-f0fc7e3ec3d4
-- title:
--   Siegel–Walfisz from character sums
-- statement:
--   Suppose that for every $A > 0$ there is $C > 0$ such that for all $x > 2$, all $q \ge 1$ with $q \le (\log x)^A$ and every non-principal character $\chi$ modulo $q$,
--   $$\Big|\sum_{n \le x}\chi(n)\Lambda(n)\Big| \le \frac{Cx}{(\log x)^A}$$
--   (`SiegelWalfiszCharStatement`). Then the Siegel–Walfisz theorem holds: for every $A > 0$ there is $C > 0$ with
--   $$E_\psi(x; q) \le \frac{Cx}{(\log x)^A} \qquad\text{for all } x > 2,\ q \ge 1,$$
--   where $E_\psi(x;q) = \max_{(a,q)=1}\big|\psi(x;q,a) - \psi(x)/\varphi(q)\big|$ (`SiegelWalfiszStatement`).
--
--   _Role:_ the orthogonality step from characters to arithmetic progressions.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SiegelWalfiszReduction.lean#L122-L228

import Mathlib
import Definitions.hex_d4.hex_64.Def_EH_SiegelWalfiszReduction

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.siegelWalfisz_of_char (h : SiegelWalfiszCharStatement) : SiegelWalfiszStatement := by sorry
