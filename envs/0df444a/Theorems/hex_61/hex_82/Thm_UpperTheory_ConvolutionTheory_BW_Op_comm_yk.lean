-- Prove2me | Theorems.hex_61.hex_82.Thm_UpperTheory_ConvolutionTheory_BW_Op_comm_yk
-- name    : UpperTheory.ConvolutionTheory.BW.Op.comm_yk
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:37:32.041168+00:00
-- url     : https://prove2.me/theorems/6182f2c2-5c47-5669-91a7-f026d2c6fa0a
-- title:
--   Op: comm yk
-- statement:
--   The Op construction uses the comm yk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/KillOp.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/KillOp.lean#L49-L54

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

theorem UpperTheory.ConvolutionTheory.BW.Op.comm_yk {T W : H →L[ℂ] H} {g : MvPolynomial (Pl K × Fin n) (MvPolynomial (Ix K n) ℂ)} (hB : Commute T B)
    (hW : Commute T W) (h1 : ∀ p, Commute T (ev (C p))) (h2 : ∀ β ∈ g.support, Commute T (ev (monomial β 1))) :
    Commute T (yk ev B W g) := by sorry
