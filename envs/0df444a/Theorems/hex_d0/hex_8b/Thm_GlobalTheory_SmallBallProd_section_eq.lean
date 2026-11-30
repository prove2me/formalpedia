-- Prove2me | Theorems.hex_d0.hex_8b.Thm_GlobalTheory_SmallBallProd_section_eq
-- name    : GlobalTheory.SmallBallProd.section_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:01:16.22531+00:00
-- url     : https://prove2.me/theorems/d08bb9ff-73ff-5f46-b965-a9296e801e59
-- title:
--   Small Ball Prod: section eq
-- statement:
--   The Small Ball Prod construction uses the section eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoProdSmallBallAsymptotics.lean#L54-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoProdSmallBallAsymptotics.lean#L54-L62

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

theorem GlobalTheory.SmallBallProd.section_eq {Y : Type*} (ρ : Y → ℝ) (c r : ℝ) (hr : 0 ≤ r) (hc : c ≤ r ^ 2) :
    {y | Real.sqrt (c + ρ y) ≤ r} = {y | Real.sqrt (ρ y) ≤ Real.sqrt (r ^ 2 - c)} := by sorry
