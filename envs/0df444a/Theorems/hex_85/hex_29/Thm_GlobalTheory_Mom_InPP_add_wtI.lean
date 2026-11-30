-- Prove2me | Theorems.hex_85.hex_29.Thm_GlobalTheory_Mom_InPP_add_wtI
-- name    : GlobalTheory.Mom.InPP.add_wtI
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:52:10.264056+00:00
-- url     : https://prove2.me/theorems/85299f88-c793-5d5b-a88f-45450dca7eb4
-- title:
--   In PP: add wt I
-- statement:
--   The In PP construction uses the add wt I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/PrCloudAddPrNode.lean#L149-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/PrCloudAddPrNode.lean#L149-L166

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

theorem GlobalTheory.Mom.InPP.add_wtI {lam μ : Fin (2 * r + k + 1) → ℝ} {t : ℝ} (h : InPP lam t μ) (dual : Bool) {l : ℕ}
    (I : Idx k r l) : InPP lam (t + l) (μ + wtI dual I) := by sorry
