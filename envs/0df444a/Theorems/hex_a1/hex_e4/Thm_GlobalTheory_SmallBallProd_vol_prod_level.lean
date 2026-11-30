-- Prove2me | Theorems.hex_a1.hex_e4.Thm_GlobalTheory_SmallBallProd_vol_prod_level
-- name    : GlobalTheory.SmallBallProd.vol_prod_level
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:01:18.301127+00:00
-- url     : https://prove2.me/theorems/a1e4094f-f84a-5145-bb37-35a9fc92fc70
-- title:
--   Small Ball Prod: vol prod level
-- statement:
--   The Small Ball Prod construction uses the vol prod level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoProdSmallBallAsymptotics.lean#L153-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoProdSmallBallAsymptotics.lean#L153-L194

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_52.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoProdSmallBallAsymptotics
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.SmallBallProd

theorem GlobalTheory.SmallBallProd.vol_prod_level (d e : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume : Measure (EuclideanSpace ℝ (Fin e))))
        {y | Real.sqrt (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) ≤ s}
      = ENNReal.ofReal (s ^ (d + e)) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + e))) 1) := by sorry
