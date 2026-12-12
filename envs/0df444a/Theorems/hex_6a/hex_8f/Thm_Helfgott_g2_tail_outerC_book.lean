-- Prove2me | Theorems.hex_6a.hex_8f.Thm_Helfgott_g2_tail_outerC_book
-- name    : Helfgott.g2_tail_outerC_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T14:49:13.464795+00:00
-- url     : https://prove2.me/theorems/6a8f3ca0-6107-5ce2-8cfd-45a79f845422
-- title:
--   Helfgott.g2_tail_outerC_book
-- statement:
--   The arithmetic evaluation of the outer sum in the reduction of $\int_{10^4}^{11815}|g_2(y)|/y\,dy$ ([H, (5.31)]): with $\Lambda=\prod_{p}(1-p^{-2})^{-1}$-type factors, $\Xi=\prod_{p\le 5000}\bigl(1+\frac{2}{p}\bigr)$ and the $d$-sum truncated at $d\le 5000$, the quantity `outerC` (a product of $\sigma(d)^2$, the Möbius signs and the $5000$-truncated Euler products) evaluates exactly to the $62$-digit integer $3.997471771572126\times10^{61}$.
-- source:
--   Helfgott, arXiv:1501.05438, (5.31); numerical evaluation of the outer factor of the $g_2$ tail.

import Mathlib
import Definitions.hex_7e.hex_ab.Def_V2T22a_G2TailNumCore

namespace Helfgott

open TernaryGoldbach.MinorArcs.G2TailNum

theorem g2_tail_outerC_book :
    outerC sV.tv sV.dl.reverse 5000 =
      39974717715721261117728802693483729514802697639698853009160571 := by sorry

end Helfgott
