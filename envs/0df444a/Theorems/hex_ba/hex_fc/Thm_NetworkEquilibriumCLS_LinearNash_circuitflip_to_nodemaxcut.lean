-- Prove2me | Theorems.hex_ba.hex_fc.Thm_NetworkEquilibriumCLS_LinearNash_circuitflip_to_nodemaxcut
-- name    : NetworkEquilibriumCLS.LinearNash.circuitflip_to_nodemaxcut
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:40:02.62819+00:00
-- url     : https://prove2.me/theorems/bafc2502-8326-4673-9dcd-6cbe594f5529
-- title:
--   Circuit-Flip reduces to Local-Node-Max-Cut (FKLMPS Theorem 4)
-- statement:
--   **Circuit-Flip** takes a feedback-free Boolean circuit $C$ with $n$ inputs and asks for an input $s\in\{0,1\}^n$ such that no single-bit flip increases the circuit value. Here the circuit value is the integer whose binary digits are the outputs, least significant first.
--
--   **Theorem.** There is a polynomial-time search reduction from Circuit-Flip to Local-Node-Max-Cut. It consists of a polynomial-time map $C\mapsto G(C)$ to vertex-weighted graphs and a polynomial-time decoder, and the decoder maps every locally optimal cut of $G(C)$ to a locally optimal input of $C$.
--
--   In FKLMPS the graph $G(C)$ combines:
--   - two Circuit Computing gadgets $C_A,C_B$, which compute the value of $C$ and an improving neighbour;
--   - Leverage, Equality and Copy gadgets;
--   - a Comparator gadget;
--   - a Flag vertex.
--
--   The decoder reads the input vertices $I_B$ when $\mathrm{Flag}=1$, and $I_A$ otherwise (Theorems 7–9).
--
--   **Formalization Note** Circuit-Flip is the maximization version `circuitFlipSearch` (circuits over AND/OR/NOT gates with any number of outputs).
-- source:
--   Fotakis, Kandiros, Lianeas, Mouzakis, Patsilinakos, Skoulakis, Node-Max-Cut and the Complexity of Equilibrium in Linear Weighted Congestion Games, arXiv:1911.08704v2, Theorem 4 (PDF p.10), §5 and Appendix C (PDF pp.26–48): proof of Theorem 4 via Theorems 7, 8, 9 and Lemmas 3–16

import Mathlib
import Definitions.hex_39.hex_50.Def_NetworkEquilibriumCLS_LinearNash_CircuitFlip
import Definitions.hex_c8.hex_10.Def_NetworkEquilibriumCLS_LinearNash_NodeMaxCut

namespace NetworkEquilibriumCLS.LinearNash

theorem circuitflip_to_nodemaxcut : SearchReduces circuitFlipSearch nodeMaxCutSearch := by sorry

end NetworkEquilibriumCLS.LinearNash
