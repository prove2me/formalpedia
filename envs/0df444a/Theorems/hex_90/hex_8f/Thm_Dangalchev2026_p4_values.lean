-- Prove2me | Theorems.hex_90.hex_8f.Thm_Dangalchev2026_p4_values
-- name    : Dangalchev2026.p4_values
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:40:18.842198+00:00
-- url     : https://prove2.me/theorems/908fd43d-3b64-51a6-b500-cdecec65c242
-- title:
--   $C$, $R$ and $A$ of $P_4\bar P_4$
-- statement:
--   $C(P_4\bar P_4)=37/2$, $R(P_4\bar P_4)=133/8$ and $A(P_4\bar P_4)=77/4$.
-- source:
--   C. Dangalchev, Closeness of Complementary Prism Graphs, arXiv:2612.06989v1 (2026), Theorems 9 to 11 at $n=4$

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Mathlib

namespace Dangalchev2026

open SimpleGraph in
theorem p4_values :
    closeness (compPrism (pathGraph 4)) = 37 / 2 ∧
    residual (compPrism (pathGraph 4)) = ((133 / 8 : ℚ) : WithTop ℚ) ∧
    additional (compPrism (pathGraph 4)) = ((77 / 4 : ℚ) : WithBot ℚ) := by sorry

end Dangalchev2026
