-- Prove2me | Theorems.hex_52.hex_c7.Thm_GlobalTheory_LieDisc_isIntegral_trace_of_isIntegral_matrix
-- name    : GlobalTheory.LieDisc.isIntegral_trace_of_isIntegral_matrix
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:46:58.928511+00:00
-- url     : https://prove2.me/theorems/52c79410-933b-4646-8461-ec5807e35896
-- title:
--   Lie Disc: is Integral trace of is Integral matrix
-- statement:
--   The Lie Disc construction uses the is Integral trace of is Integral matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EndLatticeTraceIntegral.lean#L10-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EndLatticeTraceIntegral.lean#L10-L34

import Mathlib
import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfIsIntegral
import Definitions.hex_f3.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndLatticeTraceIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieDisc
open NumberField Matrix Polynomial GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD

theorem GlobalTheory.LieDisc.isIntegral_trace_of_isIntegral_matrix {K n : Type} [Field K] [Fintype n] [DecidableEq n]
    (M : Matrix n n K) (hM : IsIntegral ℤ M) : IsIntegral ℤ M.trace := by sorry
