-- Prove2me | Theorems.hex_75.hex_0e.Thm_GlobalTheory_LevFrame_natCast_notMem
-- name    : GlobalTheory.LevFrame.natCast_notMem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:33:46.972224+00:00
-- url     : https://prove2.me/theorems/750e01e8-a55a-5c0a-898e-87be591b4562
-- title:
--   Lev Frame: nat Cast not Mem
-- statement:
--   The Lev Frame construction uses the nat Cast not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TypePrimeFramesRightTranslateDifferIntegralGL.lean#L59-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TypePrimeFramesRightTranslateDifferIntegralGL.lean#L59-L69

import Mathlib
import Definitions.hex_68.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiTopEqProd
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_b5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointRightTranslateByLevelCoupledStep
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntegralGLPrincipalCongruenceOfColsCong
import Definitions.hex_d4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralAtOfAdelicIntegralAt
import Definitions.hex_f0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypePrimeFramesRightTranslateDifferIntegralGL
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_d4.hex_e2.Thm_PI_TwistedEisensteinNonvanishing_W_NTA_natCast_notMem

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LevFrame.natCast_notMem (P : HeightOneSpectrum (𝓞 E)) (s : ℕ) (hs : Nat.Coprime s (qOf P)) :
    ((s : ℕ) : 𝓞 E) ∉ P.asIdeal := by sorry
