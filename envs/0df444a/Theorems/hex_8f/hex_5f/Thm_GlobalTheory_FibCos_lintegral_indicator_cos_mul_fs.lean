-- Prove2me | Theorems.hex_8f.hex_5f.Thm_GlobalTheory_FibCos_lintegral_indicator_cos_mul_fs
-- name    : GlobalTheory.FibCos.lintegral_indicator_cos_mul_fs
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T13:19:10.954964+00:00
-- url     : https://prove2.me/theorems/8f5f6740-9811-436a-8772-fbeb2dddc720
-- title:
--   Fib Cos: lintegral indicator cos mul fs
-- statement:
--   The Fib Cos construction uses the lintegral indicator cos mul fs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreCosinePushforwardUniform.lean#L13-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreCosinePushforwardUniform.lean#L13-L50

import Mathlib
import Definitions.hex_cf.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FsOne
import Definitions.hex_1e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StereographicMeasureChangeStatement
import Definitions.hex_50.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MobiusChangeOfVariablesStatement
import Definitions.hex_80.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreCosineExplicitFormulaStatement
import Definitions.hex_58.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreCosinePushforwardUniform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder ENNReal
set_option autoImplicit false
open GlobalTheory GlobalTheory.FibCos

theorem GlobalTheory.FibCos.lintegral_indicator_cos_mul_fs (G : Matrix (Fin 2) (Fin 2) ℂ) (hG : G.PosDef) (J : Set ℝ)
    (hJ : MeasurableSet J) :
    ∫⁻ x : ℂ, J.indicator (fun _ => (1 : ENNReal)) (cos G x) * ENNReal.ofReal (fs G x) =
      volume (J ∩ Set.Icc (0 : ℝ) 1) := by sorry
