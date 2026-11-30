-- Prove2me | Theorems.hex_4f.hex_c1.Thm_GlobalTheory_Mom_InPP_gap_ge
-- name    : GlobalTheory.Mom.InPP.gap_ge
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T03:56:28.544877+00:00
-- url     : https://prove2.me/theorems/4fc17317-0269-516f-b5a4-df9741e4b6a2
-- title:
--   In PP: gap ge
-- statement:
--   The In PP construction uses the gap ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SubsingletonIdxZero.lean#L196-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SubsingletonIdxZero.lean#L196-L203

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

theorem GlobalTheory.Mom.InPP.gap_ge {lam μ : Fin (2 * r + k + 1) → ℝ} {bv c h q : ℝ} (hμ : InPP lam q μ) (S : IsShape k r lam bv)
    (H : IsRange k r lam c h q) {a b : Fin (2 * r + k + 1)} (hab : a < b) :
    99 / 100 * (lam a - lam b) ≤ μ a - μ b := by sorry
