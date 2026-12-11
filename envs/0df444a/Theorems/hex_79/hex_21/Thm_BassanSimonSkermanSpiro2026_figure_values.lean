-- Prove2me | Theorems.hex_79.hex_21.Thm_BassanSimonSkermanSpiro2026_figure_values
-- name    : BassanSimonSkermanSpiro2026.figure_values
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:40:56.688573+00:00
-- url     : https://prove2.me/theorems/7921bd42-90db-5583-a48a-30568e61f94c
-- title:
--   Figure 1: the conductances 5/7, 11/17, 2/3, 7/11, 5/8
-- statement:
--   K_5 minus an edge has conductance 5/7; K_7 minus an edge 11/17; K_5 minus two disjoint edges 2/3; K_{1,1,3} 2/3; K_{1,1,1,3} 7/11; K_7 minus a triangle 5/8; K_{1,1,1,5} 5/8.
-- source:
--   M. Bassan, D. G. Simon, F. Skerman and S. Spiro, What are the Possible Values of the Conductance of a Graph?, arXiv:2612.13221v1 (2026), Section 1, Question 1.7 and the paragraph after it

import Definitions.hex_37.hex_27.Def_BassanSimonSkermanSpiro2026_Defs
import Mathlib

namespace BassanSimonSkermanSpiro2026

theorem figure_values :
    conductance (SimpleGraph.fromRel (fun i j : Fin 5 => i.val + j.val ≠ 1)) = 5 / 7 ∧
      conductance (SimpleGraph.fromRel (fun i j : Fin 7 => i.val + j.val ≠ 1)) = 11 / 17 ∧
      conductance (SimpleGraph.fromRel (fun i j : Fin 5 => i.val / 2 ≠ j.val / 2)) = 2 / 3 ∧
      conductance (SimpleGraph.fromRel (fun i j : Fin 5 => min i.val 2 ≠ min j.val 2)) = 2 / 3 ∧
      conductance (SimpleGraph.fromRel (fun i j : Fin 6 => min i.val 3 ≠ min j.val 3)) = 7 / 11 ∧
      conductance (SimpleGraph.fromRel (fun i j : Fin 7 => 3 ≤ i.val ∨ 3 ≤ j.val)) = 5 / 8 ∧
      conductance (SimpleGraph.fromRel (fun i j : Fin 8 => min i.val 3 ≠ min j.val 3)) = 5 / 8 := by sorry

end BassanSimonSkermanSpiro2026
