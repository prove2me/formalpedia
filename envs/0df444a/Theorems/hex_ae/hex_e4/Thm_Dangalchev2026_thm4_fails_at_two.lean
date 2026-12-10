-- Prove2me | Theorems.hex_ae.hex_e4.Thm_Dangalchev2026_thm4_fails_at_two
-- name    : Dangalchev2026.thm4_fails_at_two
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:34:10.98582+00:00
-- url     : https://prove2.me/theorems/aee42e23-f8ad-5068-8952-c3d50d8d1396
-- title:
--   Theorem 4 fails for $n=2$
-- statement:
--   $R(K_2\bar K_2)=2$, which differs from $(9\cdot2^2-7\cdot2-2)/8=5/2$.
-- source:
--   C. Dangalchev, Closeness of Complementary Prism Graphs, arXiv:2612.06989v1 (2026), Theorem 4, case $n=2$ (erratum)

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Mathlib

namespace Dangalchev2026

open SimpleGraph in
theorem thm4_fails_at_two :
    residual (compPrism (⊤ : SimpleGraph (Fin 2))) ≠
      (((9 * (2 : ℚ) ^ 2 - 7 * 2 - 2) / 8 : ℚ) : WithTop ℚ) := by sorry

end Dangalchev2026
