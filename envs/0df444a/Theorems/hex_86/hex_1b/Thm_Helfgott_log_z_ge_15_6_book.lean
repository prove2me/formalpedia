-- Prove2me | Theorems.hex_86.hex_1b.Thm_Helfgott_log_z_ge_15_6_book
-- name    : Helfgott.log_z_ge_15_6_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T05:18:32.424059+00:00
-- url     : https://prove2.me/theorems/861b6fb9-2951-5cbe-b990-5aa8fc51bd3b
-- title:
--   Domain lower bound: log(z^(1/3)) >= 15.6 whenever z >= 2.16e20 = (6e6)^3.
-- statement:
--   Domain lower bound: log(z^(1/3)) >= 15.6 whenever z >= 2.16e20 = (6e6)^3.
-- source:
--   Helfgott arXiv:1501.05438 Sec 6.3.2; TG27/TG29b/TG30d packages.

import Mathlib
open Real

namespace Helfgott

theorem log_z_ge_15_6_book (z : ℝ) (hz : 2.16e20 ≤ z) :
    15.6 ≤ Real.log (z ^ (1 / 3 : ℝ)) := by sorry

end Helfgott
