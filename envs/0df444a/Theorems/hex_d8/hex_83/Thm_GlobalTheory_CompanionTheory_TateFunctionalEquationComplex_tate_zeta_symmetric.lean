-- Prove2me | Theorems.hex_d8.hex_83.Thm_GlobalTheory_CompanionTheory_TateFunctionalEquationComplex_tate_zeta_symmetric
-- name    : GlobalTheory.CompanionTheory.TateFunctionalEquationComplex.tate_zeta_symmetric
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:09:35.252311+00:00
-- url     : https://prove2.me/theorems/d88398e3-c0c3-50ce-9652-10bfa85e5dc7
-- title:
--   Tate Functional Equation Complex: tate zeta symmetric
-- statement:
--   The Tate Functional Equation Complex construction uses the tate zeta symmetric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateIntegralAbsoluteBound.lean#L82-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateIntegralAbsoluteBound.lean#L82-L99

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_30.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanTateIntegral
import Definitions.hex_0d.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealTateLocalFactor
import Definitions.hex_3d.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateIntegralAbsoluteBound
import Theorems.hex_da.hex_1b.Thm_GlobalTheory_CompanionTheory_TateR_tate_zeta_symmetric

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

theorem GlobalTheory.CompanionTheory.TateFunctionalEquationComplex.tate_zeta_symmetric (f : ℝ → ℂ) (g : SchwartzMap ℝ ℂ) (e : Bool) (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1)
    (hf : Integrable f) (hw : Integrable (fun w => f w * ((|w| ^ (s.re - 1) : ℝ) : ℂ)))
    (hF : Integrable (fun r => 𝓕 f r * ((|r| ^ (-s.re) : ℝ) : ℂ))) :
    z1 (𝓕 f) e (1 - s) * z1 g e s
      = z1 (SchwartzMap.fourierTransformCLM ℂ g) e (1 - s) * z1 f e s := by sorry
