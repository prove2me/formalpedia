-- Prove2me | Theorems.hex_9f.hex_f1.Thm_GlobalTheory_TorsionForm_Gauge_NablaConj_genProd_fderiv
-- name    : GlobalTheory.TorsionForm.Gauge.NablaConj.genProd_fderiv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:55:37.956959+00:00
-- url     : https://prove2.me/theorems/9ff130c6-3b5e-5a9a-880d-a36c732bf359
-- title:
--   Nabla Conj: gen Prod fderiv
-- statement:
--   The Nabla Conj construction uses the gen Prod fderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NablaGaugeReframeCompat.lean#L100-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NablaGaugeReframeCompat.lean#L100-L115

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnit
import Definitions.hex_bd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapContraction
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapWedgeCompat
import Definitions.hex_5d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReframeVerticalDerivative
import Definitions.hex_b7.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivReframeHorizontalStatement
import Definitions.hex_2f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoebImaginaryPartTransformStatement
import Definitions.hex_c6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaGaugeReframeCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge GlobalTheory.TorsionForm.Gauge.NablaConj
open GlobalTheory.ExtFunctor GlobalTheory.TorsionForm.FrameContr
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}

theorem GlobalTheory.TorsionForm.Gauge.NablaConj.genProd_fderiv (ψ : V → Matrix (Fin m) (Fin m) ℂ) (b : V)
    (hψ : ∀ i k, DifferentiableAt ℝ (fun b' => ψ b' i k) b) (v : V) (M : Matrix (Fin m) (Fin m) ℂ)
    (hM : mder ψ b v = ψ b * M) (S : Finset (Fin m)) :
    DifferentiableAt ℝ (fun b' => genProd (ψ b') S) b ∧
      fderiv ℝ (fun b' => genProd (ψ b') S) b v = der M (genProd (ψ b) S) := by sorry
