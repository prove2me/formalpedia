-- Prove2me | Theorems.hex_d6.hex_ae.Thm_P06_QueryRootReductionResult
-- name    : P06_QueryRootReductionResult
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T12:39:24.316891+00:00
-- url     : https://prove2.me/theorems/d6ae58ab-06e6-5c0a-9c4d-d8e2b3400703
-- title:
--   Finite QBF root-blocker equivalence with query bounds
-- statement:
--   For positive w and x with x≤w and CNF variables below w, a strong blocker of size ≤w+x for the selector-root graph exists exactly when there is a finite existential word ex : Fin x → Bool such that every universal word univ : Fin (w−x) → Bool makes the merged assignment falsify the CNF. Every actual root-to-poison Run has a conflict; every queried next-edge strictly decreases acyclicRank; the node type has cardinality at most 3w+10x+(|CNF|+1)(maxWidth+1)+4; and queried labels are below 2w+3x+1. The rank claim is only for query=some edges. Run.stop uses terminalTarget when query=None; this package does not identify that implicit terminal normalization with a separately constructed explicit binary DAG.
-- source:
--   Formalized from P06 query-DAG research artifacts; no originality claim.

import Definitions.hex_df.hex_c1.Def_P06_QueryRootReductionModel
open QueryDAG.FiniteGridChecker QueryDAG.ExplicitReductionDAG

theorem P06_QueryRootReductionResult
    (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x) (hxw : x ≤ w)
    (hvars : ∀ clause, clause ∈ cnf → ∀ lit, lit ∈ clause → lit.1 < w) :
    ((∃ selected : Finset Nat, selected.card ≤ w + x ∧
      StronglyBlocksPoison cnf w x hw hx selected) ↔
      ∃ ex : Fin x → Bool, ∀ univ : Fin (w - x) → Bool,
        cnfSatisfied (mergeFiniteAssignments w x hxw ex univ) cnf = false) ∧
    (∀ trace, Run cnf w x hw hx (.selectW ⟨0, hw⟩) trace .poison →
      ∃ v, Conflict trace v) ∧
    (∀ n v b, query cnf w x n = some v →
      acyclicRank cnf w x hw hx (next cnf w x hw hx n b) <
        acyclicRank cnf w x hw hx n) ∧
    Fintype.card (Graph cnf w x) ≤
      3 * w + 10 * x + (cnf.length + 1) * (maxWidth cnf + 1) + 4 ∧
    (∀ n v, query cnf w x n = some v → v < 2 * w + 3 * x + 1) := by sorry
