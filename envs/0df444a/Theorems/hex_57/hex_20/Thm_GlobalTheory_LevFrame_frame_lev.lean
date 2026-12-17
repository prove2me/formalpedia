-- Prove2me | Theorems.hex_57.hex_20.Thm_GlobalTheory_LevFrame_frame_lev
-- name    : GlobalTheory.LevFrame.frame_lev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:35:46.763967+00:00
-- url     : https://prove2.me/theorems/57202bbc-362d-5850-a27e-1e93fe4b8918
-- title:
--   Lev Frame: frame lev
-- statement:
--   The Lev Frame construction uses the frame lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TypePrimeFramesRightTranslateDifferIntegralGL.lean#L197-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TypePrimeFramesRightTranslateDifferIntegralGL.lean#L197-L240

import Mathlib
import Definitions.hex_68.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiTopEqProd
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_b5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointRightTranslateByLevelCoupledStep
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntegralGLPrincipalCongruenceOfColsCong
import Definitions.hex_d4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralAtOfAdelicIntegralAt
import Definitions.hex_f0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypePrimeFramesRightTranslateDifferIntegralGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions Formalism.L2.Ker GlobalTheory.TwU GlobalTheory.TwV GlobalTheory.TwTop GlobalTheory.TopStep
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LevFrame
open Matrix GlobalTheory.CplPt
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.LevFrame.frame_lev : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a =>
  ∀ (i : ℕ) (hi : i ≤ D.R.m) (β : (St i hi).Ch) (x x₁ : UA D i hi) (κ : ((St i hi).K β).lev.U),
    x₁.1 = x.1 * κ.1 → ∀ p p₁, IsPtAd A a i hi β x p → IsPtAd A a i hi β x₁ p₁ →
    ∀ (P : SB t μ), P.1 ∈ t.Pr.vGs → ∀ (dep : SB t μ → ℕ), dep P = 1 → ∀ (Gg : GLint t.X.E (D.R.N i) P.1),
      InFrame t.seam (A.fb i hi β) dep P κ.1 Gg.1 →
      ∃ k : GLint t.X.E (D.R.N i) P.1, frsF t.sel (t.tup μ) p₁ P = frsF t.sel (t.tup μ) p P * k.1 ∧
        redGL _ P.1 k = redGL _ P.1 Gg) := by sorry
