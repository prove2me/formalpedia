-- Prove2me | Theorems.hex_97.hex_e2.Thm_GlobalTheory_Amp_NfMid_dj_pos
-- name    : GlobalTheory.Amp.NfMid.dj_pos
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:17:00.465022+00:00
-- url     : https://prove2.me/theorems/97e2f754-7d6a-5b51-aae5-26640e99a3b6
-- title:
--   Nf Mid: dj pos
-- statement:
--   The Nf Mid construction uses the dj pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormalFormFlagZeroMiddleInverseMinorOrthogonal.lean#L285-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormalFormFlagZeroMiddleInverseMinorOrthogonal.lean#L285-L293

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
variable {j : ℕ} {hj : j ≤ r} {β : Fin r → ℕ} {c : ℂ} {z z' : Fin (2 * r + k + 1) → ℂ} {g : Mat k r}

theorem GlobalTheory.Amp.NfMid.dj_pos (h : IsNormal0 k r hj β c z z' g) : 0 < Dj k r hj z z' g := by sorry
