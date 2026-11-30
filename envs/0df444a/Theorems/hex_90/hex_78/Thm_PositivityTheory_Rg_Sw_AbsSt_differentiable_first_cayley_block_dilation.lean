-- Prove2me | Theorems.hex_90.hex_78.Thm_PositivityTheory_Rg_Sw_AbsSt_differentiable_first_cayley_block_dilation
-- name    : PositivityTheory.Rg.Sw.AbsSt.differentiable_first_cayley_block_dilation
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:15:53.901922+00:00
-- url     : https://prove2.me/theorems/9078b11b-d211-52fd-8769-07f01e6d7b98
-- title:
--   Abs St: differentiable first cayley block dilation
-- statement:
--   The Abs St construction uses the differentiable first cayley block dilation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/DifferentiableSecondCayleyBlockDilation.lean#L177-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/DifferentiableSecondCayleyBlockDilation.lean#L177-L180

import Mathlib
import Definitions.hex_ba.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_TwistedScalarSection
import Definitions.hex_8f.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_DifferentiableSecondCayleyBlockDilation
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

theorem PositivityTheory.Rg.Sw.AbsSt.differentiable_first_cayley_block_dilation {n : ℕ} (X : Fin n → ℝ) (M : M2 n) (i j : Fin n) :
    Differentiable ℂ (fun z => u1 (M * aZ X z) i j) := by sorry
