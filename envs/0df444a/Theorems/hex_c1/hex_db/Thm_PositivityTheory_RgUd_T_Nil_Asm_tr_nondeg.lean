-- Prove2me | Theorems.hex_c1.hex_db.Thm_PositivityTheory_RgUd_T_Nil_Asm_tr_nondeg
-- name    : PositivityTheory.RgUd.T.Nil.Asm.tr_nondeg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:53:09.768993+00:00
-- url     : https://prove2.me/theorems/c1db00bb-5114-5f05-a611-135c75268739
-- title:
--   Asm: tr nondeg
-- statement:
--   The Asm construction uses the tr nondeg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/NilpotentHypotheses/TrNondeg.lean#L46-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/NilpotentHypotheses/TrNondeg.lean#L46-L65

import Definitions.hex_0d.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_BaseP
import Definitions.hex_52.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_NilpotentHypotheses_TrNondeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Asm
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.RgUd.T.Nil.Asm.tr_nondeg [CharZero k] {n : ℕ} (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (hZ : CR Z) (c : Z)
    (h : ∀ b : Z, trace ((b : Matrix (Fin n) (Fin n) k) * (c : Matrix (Fin n) (Fin n) k)) = 0) : c = 0 := by sorry
