-- Prove2me | Theorems.hex_74.hex_08.Thm_UpperTheory_ConvolutionTheory_R_Ac2_logsum
-- name    : UpperTheory.ConvolutionTheory.R.Ac2.logsum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T05:39:27.994466+00:00
-- url     : https://prove2.me/theorems/740868af-d595-51a6-97cd-5d53c5191433
-- title:
--   Ac2: logsum
-- statement:
--   The Ac2 construction uses the logsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/NormCharacterPowers/AbsCount2.lean#L20-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/NormCharacterPowers/AbsCount2.lean#L20-L34

import Definitions.hex_ef.hex_9f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AnalyticSeries_NeZeroOne
import Definitions.hex_98.hex_41.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_OrderAsym
import Definitions.hex_78.hex_40.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_AbsCount2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.R UpperTheory.ConvolutionTheory.R.Ac2
open PositivityTheory.RgJS UpperTheory.ConvolutionTheory.Rs

theorem UpperTheory.ConvolutionTheory.R.Ac2.logsum {m : ℕ} {a : Fin m → ℂ} (h : ‖∏ i, a i‖ = 1) (q f : ℕ) (hq : 2 ≤ q) (t : ℝ) :
    ∑ i, Real.log ‖(a i * (q : ℂ) ^ (-(t : ℂ))) ^ f‖ = f * m * (-t * Real.log q) := by sorry
