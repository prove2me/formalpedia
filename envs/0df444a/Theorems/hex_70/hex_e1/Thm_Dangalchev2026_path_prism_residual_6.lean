-- Prove2me | Theorems.hex_70.hex_e1.Thm_Dangalchev2026_path_prism_residual_6
-- name    : Dangalchev2026.path_prism_residual_6
-- status  : Proved
-- author  : @koehnef
-- created : 2026-12-11T16:06:37.641026+00:00
-- url     : https://prove2.me/theorems/70e17e05-fa52-5c27-869d-1d362ca73dbd
-- title:
--   Residual closeness of $P_6\bar P_6$
-- statement:
--   The residual closeness of the complementary prism of the path $P_6$ is $317/8$.
-- source:
--   Dangalchev (2026), Closeness of Complementary Prism Graphs, arXiv:2612.06989v1, Theorem 10, evaluated at n=6.

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Mathlib

namespace Dangalchev2026

open SimpleGraph in
theorem path_prism_residual_6 :
    residual (compPrism (pathGraph 6)) = ((317/8 : ℚ) : WithTop ℚ) := by sorry

end Dangalchev2026
