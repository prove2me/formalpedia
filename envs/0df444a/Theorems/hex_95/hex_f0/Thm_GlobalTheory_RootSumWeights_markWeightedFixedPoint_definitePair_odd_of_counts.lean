-- Prove2me | Theorems.hex_95.hex_f0.Thm_GlobalTheory_RootSumWeights_markWeightedFixedPoint_definitePair_odd_of_counts
-- name    : GlobalTheory.RootSumWeights.markWeightedFixedPoint_definitePair_odd_of_counts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:39:12.465825+00:00
-- url     : https://prove2.me/theorems/95f0eb31-c24e-5b77-916d-948405a3e226
-- title:
--   Root Sum Weights: mark Weighted Fixed Point definite Pair odd of counts
-- statement:
--   The Root Sum Weights construction uses the mark Weighted Fixed Point definite Pair odd of counts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MarkWeightedFixedPointDefinitePairOddOfCounts.lean#L32-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MarkWeightedFixedPointDefinitePairOddOfCounts.lean#L32-L111

import Mathlib
import Definitions.hex_5f.hex_17.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DPairOneIrr
import Definitions.hex_cf.hex_c7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MarkWeightedFixedPointEqDefinitePairOdd
import Definitions.hex_3a.hex_49.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_FinitelyManyMarkedClassesTermDegreeOne
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MarkedFieldPairsEquivDefiniteFieldPairsOdd
import Definitions.hex_52.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MarkedRootRealSignatureOne
import Definitions.hex_78.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DotConjTransposeMulMul
import Definitions.hex_72.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MarkWeightedFixedPointDefinitePairOddOfCounts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.LKDef
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.RootSumWeights

theorem GlobalTheory.RootSumWeights.markWeightedFixedPoint_definitePair_odd_of_counts : GlobalTheory.LKDef.MoveDefInv → GlobalTheory.RootSumWeights.CxCountRegMark → GlobalTheory.RootSumWeights.FinitelyManyMarkedClassesTermDegreeOne → GlobalTheory.RootSumWeights.MarkWeightedFixedPointEqDefinitePairOdd := by sorry
