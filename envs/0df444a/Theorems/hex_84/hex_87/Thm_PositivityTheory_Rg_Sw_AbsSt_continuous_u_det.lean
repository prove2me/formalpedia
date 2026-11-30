-- Prove2me | Theorems.hex_84.hex_87.Thm_PositivityTheory_Rg_Sw_AbsSt_continuous_u_det
-- name    : PositivityTheory.Rg.Sw.AbsSt.continuous_u_det
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:13:49.781325+00:00
-- url     : https://prove2.me/theorems/8487a58c-b296-5253-94c2-d2debd0adf20
-- title:
--   Abs St: continuous u det
-- statement:
--   The Abs St construction uses the continuous u det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/HolomorphicSectionExtensionExists.lean#L63-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/HolomorphicSectionExtensionExists.lean#L63-L71

import Mathlib
import Definitions.hex_5c.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SphericalSectionContinuousNeZero
import Definitions.hex_55.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_HolomorphicSectionExtensionExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.AbsSt.continuous_u_det (X : Fin n → ℝ) (w : ℂ) :
    Continuous fun y : GR n × ℂ => (w • (mR y.1 * Ac X y.2).toBlocks₂₁ + (mR y.1 * Ac X y.2).toBlocks₂₂).det := by sorry
