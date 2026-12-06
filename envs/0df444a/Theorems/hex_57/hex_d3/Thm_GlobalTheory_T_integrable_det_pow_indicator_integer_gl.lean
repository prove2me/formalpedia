-- Prove2me | Theorems.hex_57.hex_d3.Thm_GlobalTheory_T_integrable_det_pow_indicator_integer_gl
-- name    : GlobalTheory.T.integrable_det_pow_indicator_integer_gl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:56:11.916942+00:00
-- url     : https://prove2.me/theorems/57d3677a-fda5-5c99-bc78-4b9b1fe2d0a0
-- title:
--   T: integrable det pow indicator integer gl
-- statement:
--   The T construction uses the integrable det pow indicator integer gl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableDetPowIndicatorIntegerGlStatement.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableDetPowIndicatorIntegerGlStatement.lean#L9-L11

import Mathlib
import Definitions.hex_c5.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableDetPowIndicatorIntegerGl
import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_72.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableDetPowIndicatorIntegerGlStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integrable_det_pow_indicator_integer_gl : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (n : ℕ) (σ : ℝ), (n : ℝ) - 1 < σ →
    Integrable (fun g : GL (Fin n) k => (intM k (Fin n) (Fin n)).indicator (fun _ => (1 : ℝ)) g.val * nabs k (gdet g) ^ σ) (haarVol (KO k (Fin n))) := by sorry
