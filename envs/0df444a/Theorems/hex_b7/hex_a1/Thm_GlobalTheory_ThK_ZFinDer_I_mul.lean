-- Prove2me | Theorems.hex_b7.hex_a1.Thm_GlobalTheory_ThK_ZFinDer_I_mul
-- name    : GlobalTheory.ThK.ZFinDer.I_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:58:46.782004+00:00
-- url     : https://prove2.me/theorems/b7a15937-4e3f-52bd-a4b5-7ee8bf1252c9
-- title:
--   ZFin Der: I mul
-- statement:
--   The ZFin Der construction uses the I mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaIntegralIteratedRealDerivatives.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaIntegralIteratedRealDerivatives.lean#L10-L16

import Mathlib
import Definitions.hex_b3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombRSingleNil
import Definitions.hex_35.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralRealLineDerivativeStatement
import Definitions.hex_1e.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralRealLineSmoothStatement
import Definitions.hex_16.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralIteratedRealDerivatives
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.FiniteLevelDerivatives
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ZFinDer

theorem GlobalTheory.ThK.ZFinDer.I_mul {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {n d : ℕ} {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) (om : Rep σ X W) (Φ : (Fin n × Fin d → AF F) → ℂ)
    (h k : UA σ W.J) : M.I om Φ (h * k) = M.I om (om (1, k) Φ) h := by sorry
