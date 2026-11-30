-- Prove2me | Theorems.hex_84.hex_15.Thm_GlobalTheory_SmallBallProd_tendsto_of_two_sided
-- name    : GlobalTheory.SmallBallProd.tendsto_of_two_sided
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:08:56.444858+00:00
-- url     : https://prove2.me/theorems/84155530-0b72-40cb-8912-21506ecdfde2
-- title:
--   Small Ball Prod: tendsto of two sided
-- statement:
--   The Small Ball Prod construction uses the tendsto of two sided property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoProdSmallBallAsymptotics.lean#L196-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoProdSmallBallAsymptotics.lean#L196-L227

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_52.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoProdSmallBallAsymptotics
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

theorem GlobalTheory.SmallBallProd.tendsto_of_two_sided {f : ℝ → ENNReal} {l : Filter ℝ} {L : ENNReal}
    (h : ∀ t : ENNReal, 1 < t → t ≠ ⊤ → ∀ᶠ r in l, f r ≤ t * t * L ∧ L ≤ t * t * f r) :
    Filter.Tendsto f l (nhds L) := by sorry
