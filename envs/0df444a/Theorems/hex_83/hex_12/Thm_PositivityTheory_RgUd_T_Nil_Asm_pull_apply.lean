-- Prove2me | Theorems.hex_83.hex_12.Thm_PositivityTheory_RgUd_T_Nil_Asm_pull_apply
-- name    : PositivityTheory.RgUd.T.Nil.Asm.pull_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:25:39.836138+00:00
-- url     : https://prove2.me/theorems/8312dd67-e01e-533f-9b21-265438a9757a
-- title:
--   Asm: pull apply
-- statement:
--   The Asm construction uses the pull apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/NilpotentHypotheses/ContinuousLin.lean#L120-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/NilpotentHypotheses/ContinuousLin.lean#L120-L121

import Definitions.hex_fa.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_NilpotentHypotheses_PiZLin
import Definitions.hex_6c.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_NilpotentHypotheses_ContinuousLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Asm
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {k}
variable [CharZero k]

theorem PositivityTheory.RgUd.T.Nil.Asm.pull_apply {n : ℕ} (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (t : kˣ) (ξ : (Sp k n → ℂ) →ₗ[ℂ] ℂ)
    (f : Sp k n → ℂ) : pull Z t ξ f = ξ (f ∘ sig Z t) := by sorry
