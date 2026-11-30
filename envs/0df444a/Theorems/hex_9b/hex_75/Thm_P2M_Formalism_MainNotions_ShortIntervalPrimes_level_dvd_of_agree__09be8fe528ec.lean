-- Prove2me | Theorems.hex_9b.hex_75.Thm_P2M_Formalism_MainNotions_ShortIntervalPrimes_level_dvd_of_agree__09be8fe528ec
-- name    : P2M_Formalism_MainNotions_ShortIntervalPrimes_level_dvd_of_agree__09be8fe528ec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:04:45.200437+00:00
-- url     : https://prove2.me/theorems/9b75bc50-36e4-51e0-94ca-89d2ab1911fe
-- title:
--   P2 M Formalism Main Notions Short Interval Primes level dvd of agree  09be8fe528ec: P2 M Formalism Main Notions Short Interval Primes level dvd of agree  09be8fe528ec
-- statement:
--   The P2 M Formalism Main Notions Short Interval Primes level dvd of agree  09be8fe528ec construction uses the P2 M Formalism Main Notions Short Interval Primes level dvd of agree  09be8fe528ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FirstClaimLemmaTwoFourOfLemmaTwoThree.lean#L2854-L2871
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FirstClaimLemmaTwoFourOfLemmaTwoThree.lean#L2854-L2871

import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_44.hex_be.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmoothedRemainderRealIntegralFormula
import Definitions.hex_bb.hex_91.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpNegLeDivPowFour
import Definitions.hex_0a.hex_c9.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PrimesInProgressionCountLowerBound
import Definitions.hex_a4.hex_5c.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmallPrimeFactorSumBound
import Definitions.hex_ae.hex_d4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmoothedRemainderRealHasDerivBound
import Definitions.hex_7d.hex_bf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PsiZeroIntegral
import Definitions.hex_d5.hex_dc.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HasDerivAtLogSquareAntiderivative
import Definitions.hex_08.hex_b4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ShortIntervalImpliesProgressionsStatement
import Definitions.hex_6a.hex_61.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_CharacterEstimateOfHypothesis
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_52.hex_df.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PrimeCongruenceConditions
import Definitions.hex_cc.hex_9d.Def_Formalism_ZetaNonvanishing_GzLipschitz
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ShortIntervalPrimes
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Filter Topology DirichletCharacter

theorem P2M_Formalism_MainNotions_ShortIntervalPrimes_level_dvd_of_agree__09be8fe528ec {N M M' : ℕ} [NeZero N] (hM : M ≠ 0) (hM' : M' ≠ 0) (χ : DirichletCharacter ℂ N)
    (hp : χ.IsPrimitive) (ψ : DirichletCharacter ℂ M')
    (h : ∀ a : ℕ, a.Coprime M → χ (a : ZMod N) = ψ (a : ZMod M')) : N ∣ M' := by sorry

alias «Formalism».«MainNotions».«ShortIntervalPrimes».«level_dvd_of_agree'» := P2M_Formalism_MainNotions_ShortIntervalPrimes_level_dvd_of_agree__09be8fe528ec
