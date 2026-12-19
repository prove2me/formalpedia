-- Prove2me | Theorems.hex_4e.hex_3d.Thm_P06_TablePathBoundResult
-- name    : P06_TablePathBoundResult
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T14:04:41.212873+00:00
-- url     : https://prove2.me/theorems/4e3dec34-3b2c-51d4-82b5-f3a221fbf6d7
-- title:
--   Finite trace bound for normalized table runs
-- statement:
--   For positive w and x, every run that follows rows from a canonical subtable of the normalized adjacency table has trace length at most the acyclic rank of its starting code. In particular, every run from the selectW root following the full normalized table has length at most (cnf.length+1)(maxWidth(cnf)+1)+w+4x+9. The theorem concerns finite mathematical trace length only; it makes no machine-encoding, bit-runtime, polynomial-time construction, NP, or Σ₂-completeness claim.
-- source:
--   Published P06_EncodedQbfBlockerModel and a direct strict-rank induction for its actual TableRun relation.

import Definitions.hex_df.hex_c8.Def_P06_TablePathBoundModel
open QueryDAG.FiniteGridChecker QueryDAG.ExplicitReductionDAG P06TablePathBound

theorem P06_TablePathBoundResult
    (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x) :
    (∀ (table : List (EncodedRow cnf w x)), CanonicalTableSubtable cnf w x hw hx table →
      ∀ (source dest : Code cnf w x) (tracePrefix : List (Nat × Bool)),
        TableRun cnf w x hw hx table source tracePrefix dest →
          tracePrefix.length ≤ acyclicRank cnf w x hw hx (decode cnf w x source)) ∧
    (∀ (tracePrefix : List (Nat × Bool)) (dest : Code cnf w x),
      TableRun cnf w x hw hx (normalizedRows cnf w x hw hx)
        (encode cnf w x (.selectW ⟨0, hw⟩)) tracePrefix dest →
        tracePrefix.length ≤
          (cnf.length + 1) * (maxWidth cnf + 1) + w + 4 * x + 9) := by sorry
