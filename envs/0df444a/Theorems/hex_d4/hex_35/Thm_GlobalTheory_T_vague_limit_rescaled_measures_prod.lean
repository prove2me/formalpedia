-- Prove2me | Theorems.hex_d4.hex_35.Thm_GlobalTheory_T_vague_limit_rescaled_measures_prod
-- name    : GlobalTheory.T.vague_limit_rescaled_measures_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:53:08.775621+00:00
-- url     : https://prove2.me/theorems/d4357ae1-dcba-5a8d-aa90-9349d365b038
-- title:
--   T: vague limit rescaled measures prod
-- statement:
--   The T construction uses the vague limit rescaled measures prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VagueLimitRescaledMeasuresProdStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VagueLimitRescaledMeasuresProdStatement.lean#L6-L7

import Mathlib
import Definitions.hex_31.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VagueLimitRescaledMeasuresProd
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_29.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VagueLimitRescaledMeasuresProdStatement
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.vague_limit_rescaled_measures_prod : ∀ (α β V W : Type) [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (c : α → V) (c' : β → W) (lam : Measure V) (lam' : Measure W) [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure lam'] (d d' : ℕ), Measurable c → Measurable c' → Vag μ c lam d → Vag ν c' lam' d' → Vag (μ.prod ν) (Prod.map c c') (lam.prod lam') (d + d') := by sorry
