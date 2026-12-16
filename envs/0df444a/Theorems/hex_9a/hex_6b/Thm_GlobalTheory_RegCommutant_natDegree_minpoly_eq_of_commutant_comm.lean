-- Prove2me | Theorems.hex_9a.hex_6b.Thm_GlobalTheory_RegCommutant_natDegree_minpoly_eq_of_commutant_comm
-- name    : GlobalTheory.RegCommutant.natDegree_minpoly_eq_of_commutant_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:36:20.324942+00:00
-- url     : https://prove2.me/theorems/9a6b5e22-e055-5780-9a20-e365e2003634
-- title:
--   Reg Commutant: nat Degree minpoly eq of commutant comm
-- statement:
--   The Reg Commutant construction uses the nat Degree minpoly eq of commutant comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatDegreeMinpolyEqOfSeparableCommutantComm.lean#L107-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatDegreeMinpolyEqOfSeparableCommutantComm.lean#L107-L126

import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_f7.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEigenspacesOfSeparableMinpoly
import Definitions.hex_82.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatDegreeMinpolyEqOfSeparableCommutantComm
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

theorem GlobalTheory.RegCommutant.natDegree_minpoly_eq_of_commutant_comm : ∀ (K : Type) [Field K] [IsAlgClosed K] (k : ℕ)
    (N : Matrix (Fin k) (Fin k) K), (minpoly K N).Separable →
    (∀ A B : Matrix (Fin k) (Fin k) K, Commute A N → Commute B N → Commute A B) →
    (minpoly K N).natDegree = k := by sorry
