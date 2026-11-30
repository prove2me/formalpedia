-- Prove2me | Theorems.hex_d9.hex_9d.Thm_PositivityTheory_KB_HeightDistance_nsq_nonneg
-- name    : PositivityTheory.KB.HeightDistance.nsq_nonneg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:23:58.399641+00:00
-- url     : https://prove2.me/theorems/d99d08af-98ce-4ac3-b282-053c6dea1fb6
-- title:
--   Height Distance: nsq nonneg
-- statement:
--   The Height Distance construction uses the nsq nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeightContinuity/MatrixTupleDistortionBoundOne.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeightContinuity/MatrixTupleDistortionBoundOne.lean#L14-L15

import Mathlib
import Definitions.hex_2a.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionBoundOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.HeightDistance

theorem PositivityTheory.KB.HeightDistance.nsq_nonneg {N : ℕ} (v : Fin N → ℂ) : 0 ≤ nsq v := by sorry
