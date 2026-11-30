-- Prove2me | Theorems.hex_95.hex_72.Thm_GlobalTheory_T_frameMap_wedge_compat
-- name    : GlobalTheory.T.frameMap_wedge_compat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:55:02.836127+00:00
-- url     : https://prove2.me/theorems/9572d48d-171b-5256-b229-74233c13bf13
-- title:
--   T: frame Map wedge compat
-- statement:
--   The T construction uses the frame Map wedge compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameMapWedgeCompatStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameMapWedgeCompatStatement.lean#L9-L10

import Mathlib
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapWedgeCompat
import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_27.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapWedgeCompatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.frameMap_wedge_compat : ∀ {g : ℕ} (n : ℕ) (D : Matrix (Fin g) (Fin g) ℂ) (w : Ext (n + n + g)), (∀ c : Fin g, frameMap n D (wedge (dzb n c) w) = ∑ a, star (D⁻¹ a c) • wedge (dzb n a) (frameMap n D w)) ∧ ∀ i : Fin n, frameMap n D (wedge (dt g i) w) = wedge (dt g i) (frameMap n D w) ∧ frameMap n D (wedge (dtb g i) w) = wedge (dtb g i) (frameMap n D w) := by sorry
