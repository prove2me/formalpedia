-- Prove2me | Theorems.hex_55.hex_7d.Thm_GlobalTheory_T_natDegree_minpoly_eq_deg_centralSimple_commCentraliser
-- name    : GlobalTheory.T.natDegree_minpoly_eq_deg_centralSimple_commCentraliser
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:36:13.13643+00:00
-- url     : https://prove2.me/theorems/557d8f9f-7cf8-5aac-80ce-697056bbc0bd
-- title:
--   T: nat Degree minpoly eq deg central Simple comm Centraliser
-- statement:
--   The T construction uses the nat Degree minpoly eq deg central Simple comm Centraliser property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatDegreeMinpolyEqDegCentralSimpleCommCentraliseStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatDegreeMinpolyEqDegCentralSimpleCommCentraliseStatement.lean#L7-L8

import Mathlib
import Definitions.hex_cc.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatDegreeMinpolyEqDegCentralSimpleCommCentralise
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_85.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatDegreeMinpolyEqDegCentralSimpleCommCentraliseStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.natDegree_minpoly_eq_deg_centralSimple_commCentraliser : ∀ (F C : Type) [Field F] [Ring C] [Algebra F C] [Algebra.IsCentral F C] [IsSimpleRing C] [FiniteDimensional F C] (n : ℕ), Module.finrank F C = n ^ 2 → ∀ c : C, (minpoly F c).Separable → (∀ a b : C, Commute a c → Commute b c → Commute a b) → (minpoly F c).natDegree = n := by sorry
