-- Prove2me | Theorems.hex_c2.hex_df.Thm_Formalism_LFunctionChainParameters_ThickSetMeanBounds_CR_three_bound
-- name    : Formalism.LFunctionChainParameters.ThickSetMeanBounds.CR.three_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T09:50:00.694946+00:00
-- url     : https://prove2.me/theorems/c2dfd81d-c336-4e97-99c6-647ef14f9322
-- title:
--   CR: three bound
-- statement:
--   The CR construction uses the three bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/LipschitzWeightAndMinimum.lean#L262-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/LipschitzWeightAndMinimum.lean#L262-L286

import Definitions.hex_22.hex_e3.Def_Formalism_SizeWindowBrackets_GrowthBoundGivesRiemannHypothesis
import Definitions.hex_30.hex_c5.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_RiemannHypothesisOfPowerBound
import Definitions.hex_b2.hex_38.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_StronglyIrreducible
import Definitions.hex_4b.hex_30.Def_Formalism_ThickAverageLoss_ThickAverageProofs_Balance
import Definitions.hex_02.hex_8e.Def_Formalism_ThickAverageLoss_ThickAverageProofs_ThickAverage
import Definitions.hex_cc.hex_9d.Def_Formalism_ZetaNonvanishing_GzLipschitz
import Mathlib.NumberTheory.Chebyshev
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.ThickSetMeanBounds
open Formalism Formalism.D5 Formalism.LFunctionChainParameters.characterSumData
open Formalism.LFunctionChainParameters.ThickSetMeanBounds.CR
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

theorem Formalism.LFunctionChainParameters.ThickSetMeanBounds.CR.three_bound (D : ArithData H) (ell : AddChar (E0 × H) ℂ → ℂ) {x ε Cd CL y : ℝ} (hx : 3 ≤ x) (hCd : 0 ≤ Cd)
    (hy : |y - x| ≤ 1) (hDer : DerivInt D ell Cd) (hVal : ValuesAtX D ell x ε CL)
    (ψ : AddChar (E0 × H) ℂ) (hψ : ψ = psC ∨ ψ = chC ∨ ψ = chpsC) :
    ‖GPsi D ell ψ y‖ ≤ x ^ ((1 : ℝ) / 2 + ε) + (Real.log (x + 1) + Cd + CL * Real.log x) := by sorry
