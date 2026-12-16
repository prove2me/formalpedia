-- Prove2me | Theorems.hex_6e.hex_92.Thm_GlobalTheory_ThK_ZFinSmallStab_I_mul_right
-- name    : GlobalTheory.ThK.ZFinSmallStab.I_mul_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:14:58.046753+00:00
-- url     : https://prove2.me/theorems/6e921be9-9501-5d1e-9d4b-4879ef990bc2
-- title:
--   ZFin Small Stab: I mul right
-- statement:
--   The ZFin Small Stab construction uses the I mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilThetaImaginaryScalar.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilThetaImaginaryScalar.lean#L22-L28

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_16.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDerivativeLineWStatement
import Definitions.hex_2d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelSmoothStatement
import Definitions.hex_f2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDatumActionOfPairStatement
import Definitions.hex_21.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDataCountableRankStatement
import Definitions.hex_e1.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaVanishing
import Definitions.hex_a1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralRealLineDerivative
import Definitions.hex_e1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataThetaLinearStatement
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureLApply
import Definitions.hex_91.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearUpdate
import Definitions.hex_a4.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelDecay
import Definitions.hex_ca.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilThetaImaginaryScalar
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ZFinSmallStab
open GlobalTheory.ThetaFacInf GlobalTheory.ThetaFacInf.Fib

theorem GlobalTheory.ThK.ZFinSmallStab.I_mul_right {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {n d : ℕ} {Y : Spc F E n} {W : Spc F E d} (M : Model σ Y W) (om : Rep σ Y W)
    (Φ : (Fin n × Fin d → AF F) → ℂ) (k x : UA σ W.J) : M.I om (om (1, k) Φ) x = M.I om Φ (x * k) := by sorry
