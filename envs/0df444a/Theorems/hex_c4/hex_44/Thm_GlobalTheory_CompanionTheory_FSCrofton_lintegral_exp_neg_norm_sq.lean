-- Prove2me | Theorems.hex_c4.hex_44.Thm_GlobalTheory_CompanionTheory_FSCrofton_lintegral_exp_neg_norm_sq
-- name    : GlobalTheory.CompanionTheory.FSCrofton.lintegral_exp_neg_norm_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:45:18.854451+00:00
-- url     : https://prove2.me/theorems/c444af51-f019-52d1-a294-d2a154f991f5
-- title:
--   FSCrofton: lintegral exp neg norm sq
-- statement:
--   The FSCrofton construction uses the lintegral exp neg norm sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaussianWeightTotalMass.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaussianWeightTotalMass.lean#L19-L27

import Mathlib
import Definitions.hex_34.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JoinCol
import Definitions.hex_2a.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaMultiplicityWeight
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_a5.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaussianWeightTotalMass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.L2DbarEstimates GlobalTheory.CompanionTheory.FSCrofton
open scoped ENNReal ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FSCrofton

theorem GlobalTheory.CompanionTheory.FSCrofton.lintegral_exp_neg_norm_sq :
    ∫⁻ z : ℂ, ENNReal.ofReal (Real.exp (-‖z‖ ^ 2)) = ENNReal.ofReal Real.pi := by sorry
