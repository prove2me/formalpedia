-- Prove2me | Theorems.hex_c2.hex_4e.Thm_GlobalTheory_Mom_Flag_Iso_expect_one
-- name    : GlobalTheory.Mom.Flag.Iso.expect_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:54:39.071626+00:00
-- url     : https://prove2.me/theorems/c24e4299-e4c1-594a-a598-3e460ed55397
-- title:
--   Iso: expect one
-- statement:
--   The Iso construction uses the expect one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/PrCloudAddPrNode.lean#L112-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/PrCloudAddPrNode.lean#L112-L115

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

theorem GlobalTheory.Mom.Flag.Iso.expect_one {F : Flag k r} {A : HRep k r} {B : A.H → F.W} (hB : F.Iso A B) {w : A.H}
    (hs : w ∈ smoothVecs (k := k) (r := r) A.σ) (hw : w ≠ 0) : A.expect F.ν B (fun _ => 1) w = 1 := by sorry
