-- Prove2me | Theorems.hex_58.hex_68.Thm_PositivityTheory_Rg_Sw_Glob_AwayPf_Qf_apply
-- name    : PositivityTheory.Rg.Sw.Glob.AwayPf.Qf_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:19:01.562556+00:00
-- url     : https://prove2.me/theorems/586824f7-9cc5-59bd-9bea-4444b58a8093
-- title:
--   Away Pf: Qf apply
-- statement:
--   The Away Pf construction uses the Qf apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/AwayInC.lean#L96-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/AwayInC.lean#L96-L97

import Definitions.hex_b0.hex_32.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_AwayInB
import Definitions.hex_4e.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_AwayInC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexConjugate SchwartzMap ComplexOrder
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.AwayPf
variable {T : Type} [Fintype T] [DecidableEq T] {m n : ℕ} (τ : T)

theorem PositivityTheory.Rg.Sw.Glob.AwayPf.Qf_apply (A : T → Matrix (Fin m) (Fin m) ℂ) (w : T → ℝ) (b b' : Bsp τ m n) :
    Qf τ A w b b' = 2 * qf τ A w b b' := by sorry
