-- Prove2me | Theorems.hex_54.hex_13.Thm_GlobalTheory_GJTransfer_integrable_indicator_intM_mul_nabs_rpow
-- name    : GlobalTheory.GJTransfer.integrable_indicator_intM_mul_nabs_rpow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T17:20:59.564287+00:00
-- url     : https://prove2.me/theorems/5413a612-d072-517f-8634-95bbdaab5d7f
-- title:
--   GJTransfer: integrable indicator int M mul nabs rpow
-- statement:
--   The GJTransfer construction uses the integrable indicator int M mul nabs rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableDetPowIndicatorIntegerGl.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableDetPowIndicatorIntegerGl.lean#L14-L23

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_4a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableHaarVolOfLintegral
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralDetPowIntegerMatricesFiniteStatement
import Definitions.hex_c5.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableDetPowIndicatorIntegerGl
import Theorems.hex_70.hex_ae.Thm_GlobalTheory_StepData_MaxM_intM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit Classical
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
noncomputable section
open GlobalTheory GlobalTheory.GJTransfer

theorem GlobalTheory.GJTransfer.integrable_indicator_intM_mul_nabs_rpow : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (n : ℕ) (σ : ℝ), (n : ℝ) - 1 < σ →
    Integrable (fun g : GL (Fin n) k => (intM k (Fin n) (Fin n)).indicator (fun _ => (1 : ℝ)) g.val * nabs k (gdet g) ^ σ) (haarVol (KO k (Fin n))) := by sorry
