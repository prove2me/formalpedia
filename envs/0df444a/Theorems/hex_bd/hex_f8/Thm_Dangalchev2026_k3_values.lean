-- Prove2me | Theorems.hex_bd.hex_f8.Thm_Dangalchev2026_k3_values
-- name    : Dangalchev2026.k3_values
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:39:55.817534+00:00
-- url     : https://prove2.me/theorems/bdf89c22-7477-5c02-adbb-5eef78d9a0cf
-- title:
--   $R$ and $A$ of $K_3\bar K_3$
-- statement:
--   $R(K_3\bar K_3)=29/4$ and $A(K_3\bar K_3)=21/2$.
-- source:
--   C. Dangalchev, Closeness of Complementary Prism Graphs, arXiv:2612.06989v1 (2026), Theorems 4 and 5 at $n=3$

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Mathlib

namespace Dangalchev2026

open SimpleGraph in
theorem k3_values :
    residual (compPrism (⊤ : SimpleGraph (Fin 3))) = ((29 / 4 : ℚ) : WithTop ℚ) ∧
    additional (compPrism (⊤ : SimpleGraph (Fin 3))) = ((21 / 2 : ℚ) : WithBot ℚ) := by sorry

end Dangalchev2026
