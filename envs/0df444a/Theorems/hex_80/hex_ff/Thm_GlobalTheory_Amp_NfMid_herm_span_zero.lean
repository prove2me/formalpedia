-- Prove2me | Theorems.hex_80.hex_ff.Thm_GlobalTheory_Amp_NfMid_herm_span_zero
-- name    : GlobalTheory.Amp.NfMid.herm_span_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:10:57.84145+00:00
-- url     : https://prove2.me/theorems/80ffe5e1-94d1-5317-9b47-5b7993fc3252
-- title:
--   Nf Mid: herm span zero
-- statement:
--   The Nf Mid construction uses the herm span zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormalFormFlagZeroMiddleInverseMinorOrthogonal.lean#L160-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormalFormFlagZeroMiddleInverseMinorOrthogonal.lean#L160-L167

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_c7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagZeroMiddleInverseMinorOrthogonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NfMid
variable {k r : ℕ}

theorem GlobalTheory.Amp.NfMid.herm_span_zero {s : Set (Fin (2 * r + k + 1) → ℂ)} {v : Fin (2 * r + k + 1) → ℂ}
    (h : ∀ u ∈ s, herm (Hpk k r) v u = 0) {u : Fin (2 * r + k + 1) → ℂ} (hu : u ∈ Submodule.span ℂ s) :
    herm (Hpk k r) v u = 0 := by sorry
