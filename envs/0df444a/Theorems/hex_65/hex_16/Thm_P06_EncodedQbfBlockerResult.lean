-- Prove2me | Theorems.hex_65.hex_16.Thm_P06_EncodedQbfBlockerResult
-- name    : P06_EncodedQbfBlockerResult
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T13:23:54.687134+00:00
-- url     : https://prove2.me/theorems/651661e5-1cf1-5668-b651-6b68a6387cab
-- title:
--   Table-driven finite QBF blocker equivalence
-- statement:
--   For positive w and x≤w, a set of at most w+x variables conflicts with every poison-reaching run that follows the actual normalized adjacency rows exactly when some existential word makes every universal extension falsify the CNF. The same result proves an explicit normalized row-count bound, coverage of every normalized node, exactly three possible queryless sinks, strict rank decrease on queried transitions, and presence of both successor rows. The finite node/row bound is a mathematical size bound only; no machine encoding cost, polynomial-time construction, or general Σ₂-completeness claim is made.
-- source:
--   P06 query-DAG research artifacts and the published P06_QueryRootReductionModel definition; no bit-runtime claim.

import Definitions.hex_fd.hex_83.Def_P06_EncodedQbfBlockerModel
open QueryDAG.FiniteGridChecker QueryDAG.ExplicitReductionDAG

theorem P06_EncodedQbfBlockerResult
    (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x) (hxw : x ≤ w)
    (hvars : ∀ clause, clause ∈ cnf → ∀ lit, lit ∈ clause → lit.1 < w) :
    ((∃ selected : Finset Nat, selected.card ≤ w + x ∧
      ∀ tracePrefix, TableRun cnf w x hw hx (normalizedRows cnf w x hw hx)
          (encode cnf w x (.selectW ⟨0, hw⟩)) tracePrefix (encode cnf w x .poison) →
        ∃ v ∈ selected, Conflict tracePrefix v) ↔
      ∃ ex : Fin x → Bool, ∀ univ : Fin (w - x) → Bool,
        cnfSatisfied (mergeFiniteAssignments w x hxw ex univ) cnf = false) ∧
    (normalizedRows cnf w x hw hx).length ≤
      3 * w + 10 * x + (cnf.length + 1) * (maxWidth cnf + 1) + 4 ∧
    (∀ n : Graph cnf w x, normalizeNode cnf w x n = n →
      ∃ row ∈ normalizedRows cnf w x hw hx, row.source = encode cnf w x n) ∧
    (∀ row, row ∈ normalizedRows cnf w x hw hx → row.label = none →
      decode cnf w x row.source = .ordinaryPositive ∨
      decode cnf w x row.source = .ordinaryNegative ∨
      decode cnf w x row.source = .poison) ∧
    (∀ row, row ∈ normalizedRows cnf w x hw hx → ∀ v, row.label = some v →
      acyclicRank cnf w x hw hx (decode cnf w x row.whenFalse) <
        acyclicRank cnf w x hw hx (decode cnf w x row.source) ∧
      acyclicRank cnf w x hw hx (decode cnf w x row.whenTrue) <
        acyclicRank cnf w x hw hx (decode cnf w x row.source)) ∧
    (∀ row, row ∈ normalizedRows cnf w x hw hx →
      (∃ left ∈ normalizedRows cnf w x hw hx, left.source = row.whenFalse) ∧
      (∃ right ∈ normalizedRows cnf w x hw hx, right.source = row.whenTrue)) := by sorry
