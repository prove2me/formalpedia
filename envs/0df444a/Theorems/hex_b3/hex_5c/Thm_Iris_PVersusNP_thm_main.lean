-- Prove2me | Theorems.hex_b3.hex_5c.Thm_Iris_PVersusNP_thm_main
-- name    : Iris.PVersusNP.thm_main
-- status  : Proved
-- author  : @Frank Vega
-- created : 2026-12-12T17:02:09.304922+00:00
-- url     : https://prove2.me/theorems/b35ce32a-76e6-5693-863d-ba7fcc344427
-- title:
--   Complete search implies P = NP (SatyPy)
-- statement:
--   The graph of a CNF formula $\varphi$ has a vertex for each literal and a vertex for each clause; the two literals of every variable are adjacent, and every clause vertex is adjacent to the vertices of its literals. The clause vertices are the forbidden vertices. An independent dominating set of this graph that contains no clause vertex is exactly the set of the literals made true by a satisfying assignment, so such a set exists if and only if $\varphi$ is satisfiable. SatyPy, a SAT solver, searches for such a set.
--
--   The theorem says: suppose that some function on bit strings, computable in polynomial time by a multi-stack Turing machine, answers correctly on the binary encoding of every CNF formula $\varphi$ whether the graph of $\varphi$ has an independent dominating set without clause vertices. Then P = NP.
--
--   Polynomial time, P and NP, the encoding of CNF formulas and the language of satisfiable formulas are the published definitions of the mission "P vs NP from MAX-XOROR gap hardness" (`PNPMission.PEqNP`, `PNPMission.formulaBits`, defined with Mathlib's multi-stack Turing machines `Turing.TM2ComputableInPolyTime` on bit strings; a language is in NP when it is the projection of a language of P along witnesses of polynomial length). The statement has no other hypothesis: the Cook-Levin theorem (`PNPMission.sat_np_complete`) and the composition of two polynomial-time machines (`Turing.TM2ComputableInPolyTime.comp_of_polytime`) are used through their proved Prove2.me theorems.
--
--   The theorem and its Lean 4 formalization are in the repository iris, branch p-versus-np: https://github.com/frankvegadelgado/iris/tree/p-versus-np.
-- source:
--   https://github.com/frankvegadelgado/iris/blob/31985bd20a1a549b8a0d09d15ad64bdc97e8c397/doc/article.tex#L460

import Mathlib
import Definitions.hex_4f.hex_84.Def_Iris_PVersusNP_Defs
open Iris PNPMission Iris.PolyTime

theorem Iris.PVersusNP.thm_main (search : Iris.PVersusNP.CompleteSearch) : PNPMission.PEqNP := by sorry
