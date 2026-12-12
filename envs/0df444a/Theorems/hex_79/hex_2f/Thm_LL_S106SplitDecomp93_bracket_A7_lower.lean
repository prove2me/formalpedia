-- Prove2me | Theorems.hex_79.hex_2f.Thm_LL_S106SplitDecomp93_bracket_A7_lower
-- name    : LL_S106SplitDecomp93.bracket_A7_lower
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-11-25T03:27:26.489421+00:00
-- url     : https://prove2.me/theorems/792ff986-ef23-5eda-9358-c5c0610e0456
-- title:
--   Lower bracket $-9.260623\le A_7(3/2)$
-- statement:
--   $-9.260623\le A_7(3/2)$. The true value is $-9.2606221815\ldots$, a margin of about $8.2\cdot10^{-7}$; the bound needs $A_0$, $A_2$ and $\gamma_1$ to about seven digits.
-- source:
--   H. Riesel and R. C. Vaughan, On sums of primes, Ark. Mat. 21 1983, page 47 equations 2.20 to 2.22

import Mathlib
import Definitions.hex_c5.hex_b6.Def_LL_S106SplitDecomp93_Lsum
import Definitions.hex_74.hex_b9.Def_LL_S106SplitDecomp93_cseq
import Definitions.hex_ef.hex_55.Def_LL_S106SplitDecomp93_gamma1Seq
import Definitions.hex_7a.hex_78.Def_LL_S106SplitDecomp93_stieltjes1
import Definitions.hex_65.hex_0b.Def_LL_S106SplitDecomp93_A0
import Definitions.hex_b3.hex_32.Def_LL_S106SplitDecomp93_A1
import Definitions.hex_27.hex_83.Def_LL_S106SplitDecomp93_A2
import Definitions.hex_d0.hex_27.Def_LL_S106SplitDecomp93_A3
import Definitions.hex_dd.hex_07.Def_LL_S106SplitDecomp93_A4
import Definitions.hex_39.hex_12.Def_LL_S106SplitDecomp93_A7one
import Definitions.hex_24.hex_3f.Def_LL_S106SplitDecomp93_A7

open Real

namespace LL_S106SplitDecomp93
theorem bracket_A7_lower : -(9260623 / 1000000 : ℝ) ≤ A7 (3 / 2) := by sorry
end LL_S106SplitDecomp93
