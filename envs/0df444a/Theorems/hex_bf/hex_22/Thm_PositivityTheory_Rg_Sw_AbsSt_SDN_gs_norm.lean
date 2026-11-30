-- Prove2me | Theorems.hex_bf.hex_22.Thm_PositivityTheory_Rg_Sw_AbsSt_SDN_gs_norm
-- name    : PositivityTheory.Rg.Sw.AbsSt.SDN.gs_norm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:15:45.27706+00:00
-- url     : https://prove2.me/theorems/bf22edb6-862d-546b-96c6-ac3a4f5eab42
-- title:
--   SDN: gs norm
-- statement:
--   The SDN construction uses the gs norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/SecDerN.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/SecDerN.lean#L16-L17

import Mathlib
import Definitions.hex_ed.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SecDerSt
import Definitions.hex_58.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_GramXApply
import Definitions.hex_9e.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_WeightFactorDilation
import Definitions.hex_b2.hex_98.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SecDerN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.SDN
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.DF
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.AbsSt.SDN.gs_norm (c : ℝ) (x : Fin m → Fin n → ℂ) : ‖gs c x‖ = Real.exp (-(c * ∑ a, ∑ i, ‖x a i‖ ^ 2)) := by sorry
