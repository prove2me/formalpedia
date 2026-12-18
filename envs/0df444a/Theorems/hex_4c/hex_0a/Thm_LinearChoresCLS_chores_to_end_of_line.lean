-- Prove2me | Theorems.hex_4c.hex_0a.Thm_LinearChoresCLS_chores_to_end_of_line
-- name    : LinearChoresCLS.chores_to_end_of_line
-- status  : Open
-- author  : @Weiqiang
-- created : 2026-12-17T22:20:47.674225+00:00
-- url     : https://prove2.me/theorems/4c0a3fee-62c7-57eb-a974-7b188ef6c129
-- title:
--   Exact linear Fisher chores equilibrium reduces to End-of-Line
-- statement:
--   Consider a linear Fisher market with at least one agent and one divisible chore. All unit disutilities, earning requirements and supplies are strictly positive rationals. Write $\mathrm{ChoresCE}$ for the search problem of returning exact rational prices and an allocation that clear the market and minimize each agent's disutility subject to her earning requirement.
--
--   In the End-of-Line problem, a successor and a predecessor circuit describe a directed graph with a designated source. The reduction form of PPAD membership is
--
--   $$
--   \mathrm{ChoresCE}\ \leq_p\ \mathrm{EndOfLine}.
--   $$
--
--   The instance map and the decoder must run in polynomial time. On every valid market, the map must produce a valid circuit instance, and the decoder must turn every solution of that instance into a competitive equilibrium of the original market.
--
--   This is the PPAD part of the membership argument for linear chores. It specializes the all-bads exchange result to proportional endowments, with each agent holding the fraction $B_i/\sum_j B_j$ of each supply for earning requirements $B_i$.
--
--   **Formalization Note** The search problem on the left accepts every exact rational equilibrium, with no additional answer-length cutoff. The circuit problem uses the public binary encoding of Boolean circuits.
-- source:
--   Chaudhury, Garg, McGlaughlin and Mehta, arXiv:2008.02753, §5.2 (PDF p. 30), Theorem 22 and the all-bads extension just before it (Theorem 5 and Appendix D). Fisher specialization cited in arXiv:2205.11363, p. 3 and before Corollary 23 (PDF p. 30). Liu et al., arXiv:2611.06589, pp. 3–4.

import Mathlib
import Definitions.hex_b3.hex_6a.Def_LinearChoresCLS_ChoresSearch
import Definitions.hex_7b.hex_8d.Def_QuasiStrictNE_EndOfLine

open NetworkEquilibriumCLS.LinearNash

theorem LinearChoresCLS.chores_to_end_of_line :
    SearchReduces LinearChoresCLS.choresCESearch QuasiStrictNE.EndOfLine := by sorry
