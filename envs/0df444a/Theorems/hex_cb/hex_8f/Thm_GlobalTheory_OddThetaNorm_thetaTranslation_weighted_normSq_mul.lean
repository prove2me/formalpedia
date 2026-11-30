-- Prove2me | Theorems.hex_cb.hex_8f.Thm_GlobalTheory_OddThetaNorm_thetaTranslation_weighted_normSq_mul
-- name    : GlobalTheory.OddThetaNorm.thetaTranslation_weighted_normSq_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T10:36:02.129194+00:00
-- url     : https://prove2.me/theorems/cb8fdba6-5610-493b-905b-b738f3dc2fe2
-- title:
--   Odd Theta Norm: theta Translation weighted norm Sq mul
-- statement:
--   The Odd Theta Norm construction uses the theta Translation weighted norm Sq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OddThetaNormUnimodularLattice.lean#L71-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OddThetaNormUnimodularLattice.lean#L71-L79

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_47.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AreaBoundedOfDiscrEqOne
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LintegralLintegralNormSqRiemannTheta
import Definitions.hex_9f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DifferentiableAtDerivAtZero
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaNormUnimodularLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators UpperHalfPlane Real Pointwise
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.OddThetaNorm

theorem GlobalTheory.OddThetaNorm.thetaTranslation_weighted_normSq_mul (Λ : AddSubgroup ℂ) (t : ℂ) (g : ℂ → ℂ) (z : ℂ) :
    ‖U1 Λ t g z‖ ^ 2 * Real.exp (-π * ‖z‖ ^ 2 / area Λ) =
      ‖g (z + t)‖ ^ 2 * Real.exp (-π * ‖z + t‖ ^ 2 / area Λ) := by sorry
