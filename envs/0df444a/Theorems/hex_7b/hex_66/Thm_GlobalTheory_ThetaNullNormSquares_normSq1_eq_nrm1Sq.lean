-- Prove2me | Theorems.hex_7b.hex_66.Thm_GlobalTheory_ThetaNullNormSquares_normSq1_eq_nrm1Sq
-- name    : GlobalTheory.ThetaNullNormSquares.normSq1_eq_nrm1Sq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:00:35.003039+00:00
-- url     : https://prove2.me/theorems/7b6638a9-c5ea-5472-9d16-33f142629ac3
-- title:
--   Theta Null Norm Squares: norm Sq1 eq nrm1 Sq
-- statement:
--   The Theta Null Norm Squares construction uses the norm Sq1 eq nrm1 Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MeanSquareNormalizedThetaTwoTorsion.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MeanSquareNormalizedThetaTwoTorsion.lean#L15-L22

import Mathlib
import Definitions.hex_7f.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_JacobiThetaHalfCharacteristic
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaNormUnimodularLattice
import Definitions.hex_8c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeanSquareNormalizedThetaTwoTorsion
import Theorems.hex_33.hex_3e.Thm_P2M_GlobalTheory_IndefiniteRowSideFullHecke_JacobiThetaHalfCharacteristic_jacobiTheta__half_18bd3b7df034

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.OddThetaNorm
open scoped BigOperators UpperHalfPlane Real
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.ThetaNullNormSquares
open GlobalTheory.IndefiniteRowSideFullHecke.JacobiThetaHalfCharacteristic (thetaChar IsEvenChar IsPeriodLattice NormTheta0 jacobiTheta₂_half)

theorem GlobalTheory.ThetaNullNormSquares.normSq1_eq_nrm1Sq (Λ : AddSubgroup ℂ) (G : ℂ → ℂ) :
    GlobalTheory.Glob.IntegralWittCoefficients.normSq1 Λ G = nrm1Sq Λ G := by sorry
