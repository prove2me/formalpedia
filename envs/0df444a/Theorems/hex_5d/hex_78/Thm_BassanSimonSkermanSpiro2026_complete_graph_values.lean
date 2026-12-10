-- Prove2me | Theorems.hex_5d.hex_78.Thm_BassanSimonSkermanSpiro2026_complete_graph_values
-- name    : BassanSimonSkermanSpiro2026.complete_graph_values
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:40:30.265398+00:00
-- url     : https://prove2.me/theorems/5d78c3f4-2c73-509f-b0b5-3a355dbd65ed
-- title:
--   Section 1: conductances of K_3, K_4, K_5, K_7, K_9
-- statement:
--   h(K_3) = 1, h(K_4) = 2/3, h(K_5) = 3/4, h(K_7) = 2/3 and h(K_9) = 5/8.
-- source:
--   M. Bassan, D. G. Simon, F. Skerman and S. Spiro, What are the Possible Values of the Conductance of a Graph?, arXiv:2612.13221v1 (2026), Section 1, discussion after Proposition 1.6 and Figure 1

import Definitions.hex_37.hex_27.Def_BassanSimonSkermanSpiro2026_Defs
import Mathlib

namespace BassanSimonSkermanSpiro2026

theorem complete_graph_values :
    conductance (⊤ : SimpleGraph (Fin 3)) = 1 ∧ conductance (⊤ : SimpleGraph (Fin 4)) = 2 / 3 ∧
      conductance (⊤ : SimpleGraph (Fin 5)) = 3 / 4 ∧
      conductance (⊤ : SimpleGraph (Fin 7)) = 2 / 3 ∧
      conductance (⊤ : SimpleGraph (Fin 9)) = 5 / 8 := by sorry

end BassanSimonSkermanSpiro2026
