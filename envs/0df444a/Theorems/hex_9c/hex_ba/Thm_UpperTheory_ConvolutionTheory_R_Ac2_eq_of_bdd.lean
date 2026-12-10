-- Prove2me | Theorems.hex_9c.hex_ba.Thm_UpperTheory_ConvolutionTheory_R_Ac2_eq_of_bdd
-- name    : UpperTheory.ConvolutionTheory.R.Ac2.eq_of_bdd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T05:38:29.98662+00:00
-- url     : https://prove2.me/theorems/9cbae9c6-72f5-5735-b730-1d37ff0ef044
-- title:
--   Ac2: eq of bdd
-- statement:
--   The Ac2 construction uses the eq of bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/NormCharacterPowers/AbsCount2.lean#L50-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/NormCharacterPowers/AbsCount2.lean#L50-L58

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

theorem UpperTheory.ConvolutionTheory.R.Ac2.eq_of_bdd (N N' : ℕ) (C : ℝ) (h : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → |((N : ℝ) - N') * (-Real.log (σ - 1))| ≤ C) : N = N' := by sorry
