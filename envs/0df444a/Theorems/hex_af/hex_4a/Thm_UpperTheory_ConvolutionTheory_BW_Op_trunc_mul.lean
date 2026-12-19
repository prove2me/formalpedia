-- Prove2me | Theorems.hex_af.hex_4a.Thm_UpperTheory_ConvolutionTheory_BW_Op_trunc_mul
-- name    : UpperTheory.ConvolutionTheory.BW.Op.trunc_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:41:56.433499+00:00
-- url     : https://prove2.me/theorems/af4a733f-5281-58b0-be16-a169c470ebc3
-- title:
--   Op: trunc mul
-- statement:
--   The Op construction uses the trunc mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/KillOp.lean#L152-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/KillOp.lean#L152-L180

import Definitions.hex_82.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TensFun
import Definitions.hex_50.hex_4b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_KillOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField MvPolynomial Filter Topology UpperTheory.ConvolutionTheory PositivityTheory.Rg.Fx
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.BW UpperTheory.ConvolutionTheory.BW.Op
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  (ev : PR K n →+* (H →L[ℂ] H)) (B : H →L[ℂ] H)
variable {ev B}

theorem UpperTheory.ConvolutionTheory.BW.Op.trunc_mul (hc : ∀ c : ℂ, ev (C (C c)) = c • 1) (hB : ∀ R, Commute B (ev R)) {W : H →L[ℂ] H} (hW : am ev * B * W = W)
    (G : ℕ → MvPolynomial (Pl K × Fin n) (MvPolynomial (Ix K n) ℂ)) (hG : ∀ k β, ((G k).coeff β).totalDegree ≤ k) (d : ℕ) :
    ev (trunc d G) * W = am ev ^ d * (am ev * ∑ k ∈ Finset.range (d + 1), yk ev B (B * W) (G k)) := by sorry
