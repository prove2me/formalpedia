-- Prove2me | Theorems.hex_57.hex_f5.Thm_CEPolytopeHard_Red_gcsearch_to_gcproblem
-- name    : CEPolytopeHard.Red.gcsearch_to_gcproblem
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:22:26.86838+00:00
-- url     : https://prove2.me/theorems/57f5b30c-7019-5d82-bf0c-3200805b00a4
-- title:
--   From truncated-addition/complement circuits to fan-out-two generalized circuits
-- statement:
--   The public search problem `gcircuitSearch` at accuracy $1/1000$ — given a well-formed circuit with SUM gates $c=\min(a+b,1)$ and NEG gates $c=1-a$ in which every node feeds at most two gates, find a short rational assignment in $[0,1+\varepsilon]$ satisfying every gate within $\varepsilon$ — reduces in polynomial time to the problem of satisfying every gate of a fan-out-two generalized circuit (constant, scaling, copying, addition, subtraction, comparison gates) at tolerance $1/20000$.
--
--   Together with the public chain End-of-Line $\le$ threshold games $\le$ `gcircuitSearch`, this proves the PPAD-hardness of generalized circuits at a constant tolerance used in Theorem 4(i).
-- source:
--   Anagnostides–Daskalakis–Farina–Golowich–Sandholm–Zhang, The Complexity of Correlated Equilibria Beyond Normal-Form Games, arXiv:2605.17665 (STOC 2027 submission #988), p.20, footnote 4 (gate set of [32]); Section 2.5, p.12 (generalized circuits); public CorrelatedAuctionComplexity.Main.gcircuitSearch

import Mathlib
import Definitions.hex_ea.hex_86.Def_CorrelatedAuctionComplexity_Main_SearchProblems
import Definitions.hex_a9.hex_f9.Def_CEPolytopeHard_gcircuitProblem
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces

set_option autoImplicit false

namespace CEPolytopeHard.Red

/-- **From truncated-addition/complement circuits to fan-out-two generalized circuits**
(Anagnostides–Daskalakis–Farina–Golowich–Sandholm–Zhang, *The Complexity of Correlated Equilibria
Beyond Normal-Form Games*, arXiv:2605.17665, p.20, footnote 4: "Filos-Ratsikas, Giannakopoulos,
Hollender, Lazos, and Poças [32] have shown that PPAD-hardness holds with only (truncated) addition
and complement gates"; generalized circuits with fan-out two, Section 2.5, p.12).
The public bounded-input circuit search problem with SUM (`min(a+b,1)`) and NEG (`1 − a`) gates at
accuracy `1/1000` reduces in polynomial time to satisfying every gate of a fan-out-two generalized
circuit (constant, scaling, copying, addition, subtraction, comparison) at tolerance `1/20000`. -/
theorem gcsearch_to_gcproblem :
    CardinalMatching.SearchReduces (CorrelatedAuctionComplexity.Main.gcircuitSearch (1 / 1000))
      (gcircuitProblem (1 / 20000) 0) := by sorry

end CEPolytopeHard.Red
