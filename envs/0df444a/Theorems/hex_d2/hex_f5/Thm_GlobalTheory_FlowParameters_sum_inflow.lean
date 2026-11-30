-- Prove2me | Theorems.hex_d2.hex_f5.Thm_GlobalTheory_FlowParameters_sum_inflow
-- name    : GlobalTheory.FlowParameters.sum_inflow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T00:23:27.837+00:00
-- url     : https://prove2.me/theorems/d2f55398-671c-4d87-a03e-f2cacf496fe1
-- title:
--   Flow Parameters: sum inflow
-- statement:
--   The Flow Parameters construction uses the sum inflow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ParametersSmallBound.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ParametersSmallBound.lean#L7-L11

import Mathlib
import Definitions.hex_58.hex_f4.Def_Formalism_DropLevelBounds_Statement
import Definitions.hex_b5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ParametersSmallBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.UnitaryBoundIntegral Formalism.IncomingBounds
open GlobalTheory GlobalTheory.FlowParameters

theorem GlobalTheory.FlowParameters.sum_inflow (d : ℕ) [NeZero d] (x : ZMod d → ℕ → ℝ) (s : Finset ℕ) :
    ∑ a : ZMod d, ∑ i ∈ s, x (a - (i : ZMod d)) i = ∑ a, ∑ i ∈ s, x a i := by sorry
