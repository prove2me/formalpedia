-- Prove2me | Theorems.hex_9b.hex_33.Thm_GlobalTheory_Amp_CutQuot_continuous_act
-- name    : GlobalTheory.Amp.CutQuot.continuous_act
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T05:34:50.143107+00:00
-- url     : https://prove2.me/theorems/9b3341b0-09f3-4794-839e-206df69f9a4f
-- title:
--   Cut Quot: continuous act
-- statement:
--   The Cut Quot construction uses the continuous act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CutoffComputesBesselQuotientIntegral.lean#L99-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CutoffComputesBesselQuotientIntegral.lean#L99-L102

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_48.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CutoffComputesBesselQuotientIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.CutQuot

theorem GlobalTheory.Amp.CutQuot.continuous_act (k r : ℕ) :
    Continuous (Function.uncurry fun s x : Mt k r => lmulM (Matrix.of s) x) := by sorry
