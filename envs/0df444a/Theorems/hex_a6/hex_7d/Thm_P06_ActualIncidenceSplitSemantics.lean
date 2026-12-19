-- Prove2me | Theorems.hex_a6.hex_7d.Thm_P06_ActualIncidenceSplitSemantics
-- name    : P06_ActualIncidenceSplitSemantics
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T17:02:51.422311+00:00
-- url     : https://prove2.me/theorems/a67d928d-d13e-5003-9fb8-83a9740f48cd
-- title:
--   Semantic equivalence from actual CNF incidence splits
-- statement:
--   Given variable and clause side maps for a literal-occurrence CNF, assume only that a left clause has no right-side variable and a right clause has no left-side variable. Separator clauses may contain variables from both sides. Then the public splitCNFSat model obtained by projecting each occurrence onto its actual variable side is equivalent to existence of a satisfying assignment of the original CNF whose restrictions to the left and right variable parts are the supplied local assignments. The associated endpoint projection equivalence is proved as a corollary in the solution.
-- source:
--   P06 local construction of a faithful split from literal-occurrence incidence partitions.

import Definitions.hex_ae.hex_36.Def_P06_ActualIncidenceSplitBridge

theorem P06_ActualIncidenceSplitSemantics {V C : Type*} (vs : TreewidthEncoding.ActualIncidenceSplit.VarSide V) (cs : TreewidthEncoding.ActualIncidenceSplit.ClauseSide C) (clauses : C → List (V × Bool)) (hvalid : TreewidthEncoding.ActualIncidenceSplit.ValidSides vs cs clauses) (l : TreewidthEncoding.ActualIncidenceSplit.L vs → Bool) (r : TreewidthEncoding.ActualIncidenceSplit.R vs → Bool) : TreewidthEncoding.ActualIncidenceSplit.IncidenceSplitStatement vs cs clauses hvalid l r := by sorry
