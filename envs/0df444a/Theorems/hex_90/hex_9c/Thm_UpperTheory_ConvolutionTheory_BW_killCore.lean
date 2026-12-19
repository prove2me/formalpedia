-- Prove2me | Theorems.hex_90.hex_9c.Thm_UpperTheory_ConvolutionTheory_BW_killCore
-- name    : UpperTheory.ConvolutionTheory.BW.killCore
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T02:23:43.864438+00:00
-- url     : https://prove2.me/theorems/909cb95f-4e5d-531a-a412-55a606f2b17c
-- title:
--   BW: kill Core
-- statement:
--   The BW construction uses the kill Core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/KillCore.lean#L215-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/KillCore.lean#L215-L260

import Definitions.hex_95.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ASmooth
import Definitions.hex_f5.hex_d9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_DatDatum
import Definitions.hex_50.hex_4b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_KillOp
import Definitions.hex_ff.hex_28.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_RepOps
import Definitions.hex_a1.hex_90.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_AmpRep
import Definitions.hex_e8.hex_32.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_BandRep
import Definitions.hex_e6.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_EvExSub
import Definitions.hex_c6.hex_3c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_GenPiecesK
import Definitions.hex_d2.hex_82.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_ExistsFinMap
import Definitions.hex_71.hex_41.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_KillCore
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField MvPolynomial Filter Topology UpperTheory.ConvolutionTheory PositivityTheory.Rg.Fx GlobalTheory.CuspRep
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C PositivityTheory.Rg.Tf.Core
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.BW
open Op
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ} {μ : Measure (normOneGL K n)} [μ.IsHaarMeasure]

theorem UpperTheory.ConvolutionTheory.BW.killCore (hn : 0 < n) (𝔞 : Amp μ) (η : ℝ) (hη : 0 < η) :
    ∃ (ρ : Typ K n) (Cb : ℝ), 0 ≤ Cb ∧ ∀ ev, 𝔞.IsEv ev → ∀ P Q : LL μ →L[ℂ] LL μ,
      (∀ R : PR K n, (∀ y ∈ R.vars, y.1 ∉ 𝔞.S) → ev R ∘L P = P ∘L ev R) → Pc μ ∘L Q = 0 → P ∘L Q = 0 →
      ∀ χ : ℝ → ℝ, Continuous χ → (∀ x ≤ η / 2, χ x = 0) → ∀ F G, admitted 𝔞.S F → IsGen F G →
      (∀ (y : LL μ) (φ w : Sm K n), P y = 0 → Rep μ (𝔞.A y) w → Band Cb φ → Sph 𝔞.S φ → Killed ρ.ρ w.1 → Sph 𝔞.S w →
        IsSum G φ w → Cusp w.1) →
      ∃ C : ℝ, ∀ d : ℕ, ‖ev (trunc d G) ∘L fcalc χ 𝔞.A ∘L Q‖ ≤ C ^ (d + 1) / d.factorial := by sorry
