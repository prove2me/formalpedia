-- Prove2me | Theorems.hex_5b.hex_a5.Thm_GlobalTheory_Mom_IsRange_le_bv
-- name    : GlobalTheory.Mom.IsRange.le_bv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:55:45.915799+00:00
-- url     : https://prove2.me/theorems/5ba5e838-7b1d-5084-be0f-2ebac20b2333
-- title:
--   Is Range: le bv
-- statement:
--   The Is Range construction uses the le bv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SubsingletonIdxZero.lean#L162-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SubsingletonIdxZero.lean#L162-L167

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

theorem GlobalTheory.Mom.IsRange.le_bv {lam : Fin (2 * r + k + 1) → ℝ} {bv c h q : ℝ} (hk : 1 ≤ k) (S : IsShape k r lam bv)
    (H : IsRange k r lam c h q) : 100 * q ≤ bv := by sorry
