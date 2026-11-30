-- Prove2me | Theorems.hex_b1.hex_77.Thm_PositivityTheory_Rg_Sw_AbsSt_exp_diagonal_mul_inverse
-- name    : PositivityTheory.Rg.Sw.AbsSt.exp_diagonal_mul_inverse
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:59:35.698831+00:00
-- url     : https://prove2.me/theorems/b177233b-bff4-51eb-8586-5b424182fd02
-- title:
--   Abs St: exp diagonal mul inverse
-- statement:
--   The Abs St construction uses the exp diagonal mul inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/DifferentiableSecondCayleyBlockDilation.lean#L98-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/DifferentiableSecondCayleyBlockDilation.lean#L98-L104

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

theorem PositivityTheory.Rg.Sw.AbsSt.exp_diagonal_mul_inverse {n : ℕ} (X : Fin n → ℝ) (t : ℝ) :
    (diagonal fun j => (Real.exp (t * X j) : ℂ)) * (diagonal fun j => (Real.exp (-(t * X j)) : ℂ)) = 1 ∧
    (diagonal fun j => (Real.exp (-(t * X j)) : ℂ)) * (diagonal fun j => (Real.exp (t * X j) : ℂ)) = 1 := by sorry
