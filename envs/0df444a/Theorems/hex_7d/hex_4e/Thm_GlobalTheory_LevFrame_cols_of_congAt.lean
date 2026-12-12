-- Prove2me | Theorems.hex_7d.hex_4e.Thm_GlobalTheory_LevFrame_cols_of_congAt
-- name    : GlobalTheory.LevFrame.cols_of_congAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:33:37.144834+00:00
-- url     : https://prove2.me/theorems/7d4ecc2f-984d-5124-8130-279dfcd6286e
-- title:
--   Lev Frame: cols of cong At
-- statement:
--   The Lev Frame construction uses the cols of cong At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TypePrimeFramesRightTranslateDifferIntegralGL.lean#L180-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TypePrimeFramesRightTranslateDifferIntegralGL.lean#L180-L193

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

theorem GlobalTheory.LevFrame.cols_of_congAt {D : D7} {X : Fields} (s : Seam D X) {n : ℕ} (P : HeightOneSpectrum (𝓞 X.E)) (c : ℕ)
    (m : Sp X.E n ≃ₗ[X.E] Sp X.E n) (h : CongAt (F := D.host.F) (seamP s P) c (ratA D.host.F (seamGL s m))) (j l : Fin n) :
    IntAt P (((qOf P : X.E) ^ c)⁻¹ * (m (Pi.single j (1 : X.E)) l - (Pi.single j (1 : X.E) : Sp X.E n) l)) := by sorry
