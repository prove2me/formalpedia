-- Prove2me | Theorems.hex_94.hex_fa.Thm_GlobalTheory_Mom_HypJ_QQ_le
-- name    : GlobalTheory.Mom.HypJ.QQ_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:54:45.065225+00:00
-- url     : https://prove2.me/theorems/94faa2ee-7d57-5088-9db6-4aed3b9b833f
-- title:
--   Hyp J: QQ le
-- statement:
--   The Hyp J construction uses the QQ le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/PrCloudAddPrNode.lean#L304-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/PrCloudAddPrNode.lean#L304-L313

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

theorem GlobalTheory.Mom.HypJ.QQ_le {j : ℕ} (hJ : HypJ k r bv j) : QQ r bv ≤ (6 * bv) ^ (2 * (2 * r + 2)) := by sorry
