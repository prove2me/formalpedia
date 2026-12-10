-- Prove2me | Theorems.hex_88.hex_32.Thm_Dangalchev2026_k2_values
-- name    : Dangalchev2026.k2_values
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:39:43.691011+00:00
-- url     : https://prove2.me/theorems/8832fd12-0510-5534-a01e-cde999be38fb
-- title:
--   $C$, $R$ and $A$ of $K_2\bar K_2$
-- statement:
--   $C(K_2\bar K_2)=17/4$, $R(K_2\bar K_2)=2$ and $A(K_2\bar K_2)=5$.
-- source:
--   C. Dangalchev, Closeness of Complementary Prism Graphs, arXiv:2612.06989v1 (2026), Theorems 3 to 5 at $n=2$

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Mathlib

namespace Dangalchev2026

open SimpleGraph in
theorem k2_values :
    closeness (compPrism (⊤ : SimpleGraph (Fin 2))) = 17 / 4 ∧
    residual (compPrism (⊤ : SimpleGraph (Fin 2))) = ((2 : ℚ) : WithTop ℚ) ∧
    additional (compPrism (⊤ : SimpleGraph (Fin 2))) = ((5 : ℚ) : WithBot ℚ) := by sorry

end Dangalchev2026
