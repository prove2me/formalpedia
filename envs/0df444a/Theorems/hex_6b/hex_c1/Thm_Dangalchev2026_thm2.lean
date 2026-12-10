-- Prove2me | Theorems.hex_6b.hex_c1.Thm_Dangalchev2026_thm2
-- name    : Dangalchev2026.thm2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T03:43:39.646291+00:00
-- url     : https://prove2.me/theorems/6bc1ac86-3cd6-5b54-a13f-5a0b810e3d75
-- title:
--   Theorem 2: closeness of the complementary prism $G\bar G$
-- statement:
--   For every finite graph $G$ on $n$ vertices, $C(G\bar G)=\tfrac18\sum_u N_2(G,u)+\tfrac18\sum_u N_2(\bar G,u)+(9n^2-n)/8$.
-- source:
--   C. Dangalchev, Closeness of Complementary Prism Graphs, arXiv:2612.06989v1 (2026), Theorem 2

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Mathlib

namespace Dangalchev2026

open SimpleGraph in
theorem thm2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    closeness (compPrism G) = (1 / 8 : ℚ) * ∑ u, (n2 G u : ℚ) + (1 / 8 : ℚ) * ∑ u, (n2 Gᶜ u : ℚ) +
      (9 * (Fintype.card V : ℚ) ^ 2 - Fintype.card V) / 8 := by sorry

end Dangalchev2026
