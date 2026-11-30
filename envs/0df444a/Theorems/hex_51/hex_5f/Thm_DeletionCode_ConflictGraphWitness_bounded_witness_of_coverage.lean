-- Prove2me | Theorems.hex_51.hex_5f.Thm_DeletionCode_ConflictGraphWitness_bounded_witness_of_coverage
-- name    : DeletionCode.ConflictGraphWitness.bounded_witness_of_coverage
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T06:38:03.640247+00:00
-- url     : https://prove2.me/theorems/515f363d-c5df-4b2d-8584-03a3e7b9e7c6
-- title:
--   Conflict Graph Witness: bounded witness of coverage
-- statement:
--   The bounded-witness conclusion for the manuscript's actual finite
--   conflict graph, conditional only on its earlier separated-coverage lemma.
--
--   Source: https://github.com/eengad/deletion-codes-lean/blob/24d093a4db95895a7206d8a23dbe2d7922258701/DeletionCode/ConflictGraphWitness.lean#L68-L77
-- source:
--   https://github.com/eengad/deletion-codes-lean/blob/24d093a4db95895a7206d8a23dbe2d7922258701/DeletionCode/ConflictGraphWitness.lean#L68-L77

import Definitions.hex_99.hex_14.Def_DeletionCode_FiniteConflictGraph
import Definitions.hex_d1.hex_80.Def_DeletionCode_WordGraphWitness
import Definitions.hex_e9.hex_87.Def_DeletionCode_CircleHash
import Definitions.hex_a8.hex_09.Def_DeletionCode_ConflictGraphWitness
set_option autoImplicit true
open DeletionCode DeletionCode.ConflictGraphWitness
open Windows HeaderRecovery SignedSupport SignedRuleCount RuleSetGraph
open ConnectedBlocks AlignmentTrace WitnessCases

theorem DeletionCode.ConflictGraphWitness.bounded_witness_of_coverage {t k n Q : ℕ} (ht : 2 ≤ t) (hQ : 2 ≤ Q)
    (H : Spectrum k →+ UnitAddCircle) (hcoverage : SeparatedCoverage t k n)
    (x : Vertex (n := n) t Q H)
    (hnot : ¬ ((graph t Q H).connectedComponentMk x).toSimpleGraph.Colorable 2) :
    ∃ U : RuleSet k,
      Witness t k (spectrum k x.val) (surviving t Q H) U ∧
      ManuscriptCounting.GeneratingSet t (padBits x.val) n k U.card (componentCount U) U := by sorry
