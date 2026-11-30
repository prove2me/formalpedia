-- Prove2me | Theorems.hex_6d.hex_83.Thm_GlobalTheory_Mom_HRep_expect_le_iff
-- name    : GlobalTheory.Mom.HRep.expect_le_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:54:43.148351+00:00
-- url     : https://prove2.me/theorems/6d83743d-2ee2-5185-a160-a74ab4fd639f
-- title:
--   HRep: expect le iff
-- statement:
--   The HRep construction uses the expect le iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/PrCloudAddPrNode.lean#L107-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/PrCloudAddPrNode.lean#L107-L110

import Mathlib
import Definitions.hex_a8.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero
import Definitions.hex_12.hex_62.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PrCloudAddPrNode
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Mom
variable {k r : ℕ}
attribute [instance] Flag.nG Flag.iP

theorem GlobalTheory.Mom.HRep.expect_le_iff (A : HRep k r) {W : Type} [NormedAddCommGroup W] (ν : Measure (Mt k r)) (B : A.H → W)
    (φ : Mat k r → ℝ) {w : A.H} (hw : w ≠ 0) (C : ℝ≥0∞) :
    A.expect ν B φ w ≤ C ↔ A.mass ν B φ w ≤ C * ‖w‖ₑ ^ 2 := by sorry
