-- Prove2me | Theorems.hex_cb.hex_8e.Thm_PositivityTheory_RgUd_T_Nil_Asm_bop_agree
-- name    : PositivityTheory.RgUd.T.Nil.Asm.bop_agree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:27:54.324129+00:00
-- url     : https://prove2.me/theorems/cb8ed828-9b8b-5828-bb57-c9e784fa0e65
-- title:
--   Asm: bop agree
-- statement:
--   The Asm construction uses the bop agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/NilpotentHypotheses/ContinuousLin.lean#L179-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/NilpotentHypotheses/ContinuousLin.lean#L179-L187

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

theorem PositivityTheory.RgUd.T.Nil.Asm.bop_agree {n : ℕ} (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (hZ : CR Z) (t : kˣ) (x : ℝ)
    {η η' : (Sp k n → ℂ) →ₗ[ℂ] ℂ} (h : Agree η η') : Agree (Bop Z t x η) (Bop Z t x η') := by sorry
