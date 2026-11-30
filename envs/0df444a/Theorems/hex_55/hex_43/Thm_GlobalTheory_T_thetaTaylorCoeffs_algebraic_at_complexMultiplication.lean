-- Prove2me | Theorems.hex_55.hex_43.Thm_GlobalTheory_T_thetaTaylorCoeffs_algebraic_at_complexMultiplication
-- name    : GlobalTheory.T.thetaTaylorCoeffs_algebraic_at_complexMultiplication
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:54:02.75757+00:00
-- url     : https://prove2.me/theorems/554386db-092a-5341-a494-742c477bc14a
-- title:
--   T: theta Taylor Coeffs algebraic at complex Multiplication
-- statement:
--   The T construction uses the theta Taylor Coeffs algebraic at complex Multiplication property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaTaylorCoeffsAlgebraicAtComplexMultiplicatioStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaTaylorCoeffsAlgebraicAtComplexMultiplicatioStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTaylorCoeffsAlgebraicAtComplexMultiplicatio
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_93.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTaylorCoeffsAlgebraicAtComplexMultiplicatioStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.thetaTaylorCoeffs_algebraic_at_complexMultiplication : ∀ D : D7, useAlg D := by sorry
