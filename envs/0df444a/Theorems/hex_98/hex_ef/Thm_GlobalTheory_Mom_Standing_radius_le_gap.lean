-- Prove2me | Theorems.hex_98.hex_ef.Thm_GlobalTheory_Mom_Standing_radius_le_gap
-- name    : GlobalTheory.Mom.Standing.radius_le_gap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:58:45.696183+00:00
-- url     : https://prove2.me/theorems/98efa16b-fb82-507b-9057-2c96373afebf
-- title:
--   Standing: radius le gap
-- statement:
--   The Standing construction uses the radius le gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/PrCloudAddPrNode.lean#L233-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/PrCloudAddPrNode.lean#L233-L235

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
variable {c Ch Cg C₀ bv h q : ℝ} {P : Mat k r} {lam μ : Fin (2 * r + k + 1) → ℝ}
  {R : (Fin (2 * r + k + 1) → ℝ) → HRep k r}
open GlobalTheory.Mom.Standing

theorem GlobalTheory.Mom.Standing.radius_le_gap (H : Standing k r c Ch Cg C₀ P lam bv h q R) {i j : Fin (2 * r + k + 1)} (hij : i < j) :
    100 * q ≤ lam i - lam j := by sorry
