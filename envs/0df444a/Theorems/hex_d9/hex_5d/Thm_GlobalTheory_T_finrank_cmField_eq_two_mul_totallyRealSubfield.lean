-- Prove2me | Theorems.hex_d9.hex_5d.Thm_GlobalTheory_T_finrank_cmField_eq_two_mul_totallyRealSubfield
-- name    : GlobalTheory.T.finrank_cmField_eq_two_mul_totallyRealSubfield
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:25:39.953012+00:00
-- url     : https://prove2.me/theorems/d95de226-8f9d-5be3-a22a-2d7a325875b9
-- title:
--   T: finrank cm Field eq two mul totally Real Subfield
-- statement:
--   The T construction uses the finrank cm Field eq two mul totally Real Subfield property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankCmFieldEqTwoMulTotallyRealSubfieldStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankCmFieldEqTwoMulTotallyRealSubfieldStatement.lean#L12-L13

import Mathlib
import Definitions.hex_15.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankCmFieldEqTwoMulTotallyRealSubfield
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_89.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankCmFieldEqTwoMulTotallyRealSubfieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finrank_cmField_eq_two_mul_totallyRealSubfield : ∀ D : D7, Module.finrank ℚ D.host.E = Module.finrank ℚ D.host.F * 2 := by sorry
