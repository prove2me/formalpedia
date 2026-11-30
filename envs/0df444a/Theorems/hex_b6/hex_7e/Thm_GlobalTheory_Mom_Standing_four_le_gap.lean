-- Prove2me | Theorems.hex_b6.hex_7e.Thm_GlobalTheory_Mom_Standing_four_le_gap
-- name    : GlobalTheory.Mom.Standing.four_le_gap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:52:05.382826+00:00
-- url     : https://prove2.me/theorems/b67e21da-12fd-5e06-bc6b-c1a4bd5ef57f
-- title:
--   Standing: four le gap
-- statement:
--   The Standing construction uses the four le gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/PrCloudAddPrNode.lean#L250-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/PrCloudAddPrNode.lean#L250-L255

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

theorem GlobalTheory.Mom.Standing.four_le_gap (H : Standing k r c Ch Cg C₀ P lam bv h q R) (hμ : InPP lam (q + r + 2) μ)
    {i j : Fin (2 * r + k + 1)} (hij : i < j) : 4 ≤ μ i - μ j := by sorry
