-- Prove2me | Theorems.hex_81.hex_61.Thm_GlobalTheory_RegCommutant_finrank_le_natDegree_minpoly
-- name    : GlobalTheory.RegCommutant.finrank_le_natDegree_minpoly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:37:09.210636+00:00
-- url     : https://prove2.me/theorems/81610383-ec94-5e1c-bfcc-ada50c523bd7
-- title:
--   Reg Commutant: finrank le nat Degree minpoly
-- statement:
--   The Reg Commutant construction uses the finrank le nat Degree minpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatDegreeMinpolyEqOfSeparableCommutantComm.lean#L24-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatDegreeMinpolyEqOfSeparableCommutantComm.lean#L24-L105

import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_f7.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEigenspacesOfSeparableMinpoly
import Definitions.hex_82.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatDegreeMinpolyEqOfSeparableCommutantComm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical ComplexOrder
open GlobalTheory GlobalTheory.RegCommutant

theorem GlobalTheory.RegCommutant.finrank_le_natDegree_minpoly (K V : Type) [Field K] [IsAlgClosed K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (T : Module.End K V) (hs : (minpoly K T).Separable)
    (hc : ∀ a b : Module.End K V, Commute a T → Commute b T → Commute a b) :
    Module.finrank K V ≤ (minpoly K T).natDegree := by sorry
