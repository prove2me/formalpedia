-- Prove2me | Theorems.hex_9f.hex_f0.Thm_PI_ScPiBuildW_Tens_tensOp_one
-- name    : PI.ScPiBuildW.Tens.tensOp_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T08:22:00.885026+00:00
-- url     : https://prove2.me/theorems/9ff07014-f0a6-4091-ac2a-5af008ab7312
-- title:
--   Tens: tens Op one
-- statement:
--   The Tens construction uses the tens Op one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TensorFrameConstruction/ContinuousOnTensOp.lean#L114-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TensorFrameConstruction/ContinuousOnTensOp.lean#L114-L115

import Mathlib
import Definitions.hex_9c.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TensorFrameConstruction_ContinuousOnTensOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module
open PI PI.ScPiBuildW PI.ScPiBuildW.Tens
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {Vl : ι → Type} [∀ i, NormedAddCommGroup (Vl i)] [∀ i, InnerProductSpace ℂ (Vl i)]
  [∀ i, FiniteDimensional ℂ (Vl i)]

theorem PI.ScPiBuildW.Tens.tensOp_one : tensOp (fun i => (1 : Vl i →L[ℂ] Vl i)) = 1 := by sorry
