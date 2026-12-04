-- Prove2me | Theorems.hex_92.hex_83.Thm_GlobalTheory_CompanionTheory_ModelS_SkewInt_curve_hasDerivAt
-- name    : GlobalTheory.CompanionTheory.ModelS.SkewInt.curve_hasDerivAt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:23:21.333633+00:00
-- url     : https://prove2.me/theorems/9283742d-d3b7-511b-904a-1eabba3d52c3
-- title:
--   Skew Int: curve has Deriv At
-- statement:
--   The Skew Int construction uses the curve has Deriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralRightDerivativeEqZero.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralRightDerivativeEqZero.lean#L37-L44

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_c4.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralRightDerivativeEqZero
import Theorems.hex_f6.hex_e0.Thm_Formalism_FourierDecayAlt_P_B5_curve_hasDerivAt
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModelS GlobalTheory.CompanionTheory.ModelS.SkewInt

theorem GlobalTheory.CompanionTheory.ModelS.SkewInt.curve_hasDerivAt {n : ℕ} (k X : Mat n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => k * (NormedSpace.exp (s • X) : Mat n)) (k * NormedSpace.exp (t • X) * X) t := by sorry
