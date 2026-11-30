-- Prove2me | Theorems.hex_a2.hex_f2.Thm_ExpansionBudgetDAG_capped_sizes_match_literal_expansion
-- name    : ExpansionBudgetDAG.capped_sizes_match_literal_expansion
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-29T12:29:01.878521+00:00
-- url     : https://prove2.me/theorems/a2f27b56-a67f-5663-bf26-33e2c6aedcff
-- title:
--   Exact capped expansion size for ordered definition DAGs
-- statement:
--   For every node in an ordered definition DAG, the saturating dynamic program returns the exact expansion size when it is at most B and the B+1 sentinel otherwise.
-- source:
--   TradeCatLabs, P07, budget test for direct expansion without materializing the expanded proof, research revision d537951f10171dc0390d68317485d3b2b7b284ad, 2026-11-29.

import Definitions.hex_8d.hex_87.Def_ExpansionBudgetDAG

theorem ExpansionBudgetDAG.capped_sizes_match_literal_expansion (budget : Nat) (nodes : List ExpansionBudgetDAG.Node) : ExpansionBudgetDAG.boundedSizes budget nodes = (ExpansionBudgetDAG.expansions nodes).map (fun s => min (budget+1) s.length) := by sorry
