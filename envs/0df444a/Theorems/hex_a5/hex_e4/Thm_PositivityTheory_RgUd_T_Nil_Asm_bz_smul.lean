-- Prove2me | Theorems.hex_a5.hex_e4.Thm_PositivityTheory_RgUd_T_Nil_Asm_bz_smul
-- name    : PositivityTheory.RgUd.T.Nil.Asm.bz_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:27:57.716286+00:00
-- url     : https://prove2.me/theorems/a5e413f1-915e-5620-bd8b-6bdaf7b23ce6
-- title:
--   Asm: bz smul
-- statement:
--   The Asm construction uses the bz smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/NilpotentHypotheses/ContinuousLin.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/NilpotentHypotheses/ContinuousLin.lean#L39-L43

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

theorem PositivityTheory.RgUd.T.Nil.Asm.bz_smul {n : ℕ} {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)} (c : k) {x : Matrix (Fin n) (Fin n) k}
    (hx : x ∈ Bz Z) : c • x ∈ Bz Z := by sorry
