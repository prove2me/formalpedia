-- Prove2me | Theorems.hex_6b.hex_8f.Thm_P06_FiniteCNFQueryGrid
-- name    : P06_FiniteCNFQueryGrid
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T09:53:51.450304+00:00
-- url     : https://prove2.me/theorems/6b8f3835-888e-518d-bf25-dc3bf5c9f6e1
-- title:
--   A finite acyclic query grid checks CNF satisfaction
-- statement:
--   For any finite CNF represented as a list of clauses and any fixed Boolean assignment, the defined grid checker has (m+1)(w+1)+2 nodes, where m is the clause count and w the maximum clause width. From every grid state an assignment-consistent run terminates, and from the initial state a run reaches the designated poison terminal exactly when the assignment satisfies the CNF. This includes empty formulas and empty clauses. The theorem concerns consistent evaluations of the checker only; it does not classify arbitrary syntactic conflict paths or prove a complexity reduction.
-- source:
--   P06 research archive, query-DAG conflict annotation; finite CNF-checker component; no originality claim.

import Definitions.hex_f6.hex_d9.Def_P06_FiniteCNFGridModel

theorem P06_FiniteCNFQueryGrid (cnf : QueryDAG.FiniteGridChecker.CNF)
    (a : QueryDAG.FiniteGridChecker.Assignment) :
    Fintype.card (QueryDAG.FiniteGridChecker.Node cnf.length
      (QueryDAG.FiniteGridChecker.maxWidth cnf)) =
        (cnf.length + 1) * (QueryDAG.FiniteGridChecker.maxWidth cnf + 1) + 2 ∧
    (∀ s : QueryDAG.FiniteGridChecker.GridNode cnf (QueryDAG.FiniteGridChecker.maxWidth cnf),
      ∃ trace dest, QueryDAG.FiniteGridChecker.GridRun a cnf s trace dest) ∧
    ((∃ trace, QueryDAG.FiniteGridChecker.GridRun a cnf (.grid 0 0) trace .poison) ↔
      QueryDAG.FiniteGridChecker.cnfSatisfied a cnf = true) := by sorry
