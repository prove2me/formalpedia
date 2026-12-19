-- Prove2me | Theorems.hex_8e.hex_0e.Thm_P06_EncodedRowsResult
-- name    : P06_EncodedRowsResult
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T12:48:01.311062+00:00
-- url     : https://prove2.me/theorems/8e0e0402-9b7b-5675-9e11-5ddd8865c123
-- title:
--   Exact row count, node coverage, and encoded trace bound
-- statement:
--   For positive w and x, the explicit code list covers every node code and has exactly 3w+10x+(|CNF|+1)(maxWidth+1)+4 entries. The graph/code conversion is a constructive equivalence. Mapping each code to one encoded row yields the same exact row count and a row for every graph node with the specified query and compressed successors. For query-labeled rows, both successor ranks are strictly lower than the source rank. Every EncodedRun from the selector root has trace length at most (|CNF|+1)(maxWidth+1)+9+4x+w.
-- source:
--   Formalized from P06 query-DAG research artifacts; no originality claim.

import Definitions.hex_8e.hex_a5.Def_P06_EncodedRowsModel
open QueryDAG.FiniteGridChecker QueryDAG.ExplicitReductionDAG

theorem P06_EncodedRowsResult (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x) :
    (∀ c : Code cnf w x, c ∈ enumerateCodes cnf w x) ∧
    (enumerateCodes cnf w x).length =
      3 * w + 10 * x + (cnf.length + 1) * (maxWidth cnf + 1) + 4 ∧
    Nonempty (Graph cnf w x ≃ Code cnf w x) ∧
    (encodedRows cnf w x hw hx).length =
      3 * w + 10 * x + (cnf.length + 1) * (maxWidth cnf + 1) + 4 ∧
    (∀ n : Graph cnf w x, ∃ row ∈ encodedRows cnf w x hw hx,
      row.source = encode cnf w x n ∧ row.label = query cnf w x n ∧
      row.whenFalse = encode cnf w x (compressedNext cnf w x hw hx n false) ∧
      row.whenTrue = encode cnf w x (compressedNext cnf w x hw hx n true)) ∧
    (∀ row ∈ encodedRows cnf w x hw hx, ∀ v,
      row.label = some v →
      acyclicRank cnf w x hw hx (decode cnf w x row.whenFalse) <
        acyclicRank cnf w x hw hx (decode cnf w x row.source) ∧
      acyclicRank cnf w x hw hx (decode cnf w x row.whenTrue) <
        acyclicRank cnf w x hw hx (decode cnf w x row.source)) ∧
    (∀ {dest : Graph cnf w x} {trace : List (Nat × Bool)},
      EncodedRun cnf w x hw hx (.selectW ⟨0, hw⟩) trace dest →
      trace.length ≤ (cnf.length + 1) * (maxWidth cnf + 1) + 9 + 4 * x + w) := by sorry
