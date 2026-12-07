-- Prove2me | Theorems.hex_b4.hex_18.Thm_GlobalTheory_CompanionTheory_TateFunctionalEquationComplex_integrable_chR
-- name    : GlobalTheory.CompanionTheory.TateFunctionalEquationComplex.integrable_chR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:50:03.346257+00:00
-- url     : https://prove2.me/theorems/b4187ad3-e34e-5a91-91c1-591995ff8ec0
-- title:
--   Tate Functional Equation Complex: integrable ch R
-- statement:
--   The Tate Functional Equation Complex construction uses the integrable ch R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateIntegralAbsoluteBound.lean#L13-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateIntegralAbsoluteBound.lean#L13-L51

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_30.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanTateIntegral
import Definitions.hex_0d.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealTateLocalFactor
import Definitions.hex_3d.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateIntegralAbsoluteBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Complex Ad3 Ad3.LR Ad3.LR.C
open scoped FourierTransform
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TateFunctionalEquationComplex

theorem GlobalTheory.CompanionTheory.TateFunctionalEquationComplex.integrable_chR (F : ℝ → ℂ) (e : Bool) (s : ℂ) (hm : AEStronglyMeasurable F volume)
    (h : Integrable (fun x : ℝ => F x * ((|x| ^ (s.re - 1) : ℝ) : ℂ))) :
    Integrable (fun a : ℝˣ => F a * chR e s a) mulR := by sorry
