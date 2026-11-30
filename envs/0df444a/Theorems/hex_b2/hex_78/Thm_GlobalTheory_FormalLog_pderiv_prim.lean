-- Prove2me | Theorems.hex_b2.hex_78.Thm_GlobalTheory_FormalLog_pderiv_prim
-- name    : GlobalTheory.FormalLog.pderiv_prim
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T13:37:07.820433+00:00
-- url     : https://prove2.me/theorems/b278d7c9-6c15-4bc8-8e7d-28921e350e01
-- title:
--   Formal Log: pderiv prim
-- statement:
--   The Formal Log construction uses the pderiv prim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/ConstantCoeffPrim.lean#L30-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/ConstantCoeffPrim.lean#L30-L71

import Mathlib
import Definitions.hex_42.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_EqCOfPderivZero
import Definitions.hex_44.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ConstantCoeffPrim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries
open GlobalTheory GlobalTheory.FormalLog
variable {k : Type} [CommRing k] [Algebra ℚ k] {τ : Type} [Fintype τ] [DecidableEq τ]

theorem GlobalTheory.FormalLog.pderiv_prim (ω : τ → MvPowerSeries τ k)
    (hω : ∀ a c, pderiv k c (ω a) = pderiv k a (ω c)) (v : τ) : pderiv k v (prim ω) = ω v := by sorry
