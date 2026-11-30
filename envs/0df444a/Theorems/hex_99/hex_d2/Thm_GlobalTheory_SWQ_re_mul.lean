-- Prove2me | Theorems.hex_99.hex_d2.Thm_GlobalTheory_SWQ_re_mul
-- name    : GlobalTheory.SWQ.re_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:29:26.926969+00:00
-- url     : https://prove2.me/theorems/99d2972d-92fc-556b-a9d7-ad4343d26eb4
-- title:
--   SWQ: re mul
-- statement:
--   The SWQ construction uses the re mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousBdGen.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousBdGen.lean#L21-L26

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_8b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousBdGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SWQ
variable {F : Type} [Field F] [NumberField F] {N : ℕ}

theorem GlobalTheory.SWQ.re_mul [IsTotallyReal F] (x y : Ainf F) (w : InfinitePlace F) :
    re (x * y) w = re x w * re y w := by sorry
