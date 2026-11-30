-- Prove2me | Theorems.hex_67.hex_d0.Thm_GlobalTheory_Mom_IsRange_le_gap
-- name    : GlobalTheory.Mom.IsRange.le_gap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T03:51:20.878298+00:00
-- url     : https://prove2.me/theorems/67d0f254-58fc-4827-8f01-5cce10fed1d4
-- title:
--   Is Range: le gap
-- statement:
--   The Is Range construction uses the le gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SubsingletonIdxZero.lean#L169-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SubsingletonIdxZero.lean#L169-L189

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_a8.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero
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
attribute [instance] HRep.nG HRep.iP
variable {k r : ℕ}

theorem GlobalTheory.Mom.IsRange.le_gap {lam : Fin (2 * r + k + 1) → ℝ} {bv c h q : ℝ} (S : IsShape k r lam bv)
    (H : IsRange k r lam c h q) {a b : Fin (2 * r + k + 1)} (hab : a < b) : 100 * q ≤ lam a - lam b := by sorry
