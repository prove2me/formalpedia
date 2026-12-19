-- Prove2me | Theorems.hex_7d.hex_df.Thm_P06_ExactAndSplitEndpointBoundResult
-- name    : P06_ExactAndSplitEndpointBoundResult
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T13:31:22.843943+00:00
-- url     : https://prove2.me/theorems/7ddfc80b-3322-57f6-9a67-9c2d296bb3dc
-- title:
--   Exact AND endpoint bound under a faithful split
-- statement:
--   For a finite split CNF with separator variables S and separator clauses CS, suppose its satisfying split assignments soundly encode an exact AND relation and every exact global input/output assignment has a satisfying split lift. Assume the split/global port maps agree on selected witness edges and each selected source input is fixed to true while its target input is the corresponding bit. Then k ≤ s whenever |S|+|CS| ≤ s. This is conditional on the stated soundness, completeness, and port-map hypotheses; it does not establish that a tree decomposition supplies them.
-- source:
--   P06 local exact-AND/split-CNF endpoint bridge formalization.

import Definitions.hex_f2.hex_56.Def_P06_ExactAndSplitEndpointBoundStatement

theorem P06_ExactAndSplitEndpointBoundResult
    {V E L R S CL CR CS : Type*} {k s : Nat}
    [Fintype L] [Fintype R] [Fintype S] [Fintype CL] [Fintype CR] [Fintype CS]
    (source target : E → V) (witness : Fin k → E)
    (encoded : (V → Bool) → (E → Bool) → Prop)
    (hExact : TreewidthEncoding.PairWidth.ExactAndProjection source target encoded)
    (leftClauses : CL → TreewidthEncoding.LeftCNFClause L S)
    (rightClauses : CR → TreewidthEncoding.RightCNFClause R S)
    (separatorClauses : CS → TreewidthEncoding.SeparatorCNFClause L R S)
    (leftInputPort leftOutputPort : Fin k → L) (rightEndpointPort : Fin k → R)
    (inputFor : (Fin k → Bool) → V → Bool)
    (hLeft : ∀ x i, inputFor x (source (witness i)) = true)
    (hRight : ∀ x i, inputFor x (target (witness i)) = x i)
    (readInput : (L → Bool) → (R → Bool) → V → Bool)
    (readOutput : (L → Bool) → (R → Bool) → E → Bool)
    (hSound : ∀ l r, TreewidthEncoding.splitCNFSat leftClauses rightClauses separatorClauses l r →
      encoded (readInput l r) (readOutput l r))
    (hComplete : ∀ inp out, encoded inp out → ∃ l r,
      TreewidthEncoding.splitCNFSat leftClauses rightClauses separatorClauses l r ∧ readInput l r = inp)
    (hLeftPort : ∀ l r i,
      readInput l r (source (witness i)) = l (leftInputPort i))
    (hRightPort : ∀ l r i,
      readInput l r (target (witness i)) = r (rightEndpointPort i))
    (hOutputPort : ∀ l r i,
      readOutput l r (witness i) = l (leftOutputPort i))
    (hBag : Fintype.card S + Fintype.card CS ≤ s) :
    P06_ExactAndSplitEndpointBoundStatement source target witness encoded hExact
      leftClauses rightClauses separatorClauses leftInputPort leftOutputPort
      rightEndpointPort inputFor hLeft hRight readInput readOutput hSound hComplete
      hLeftPort hRightPort hOutputPort hBag := by sorry
