-- Prove2me | Theorems.hex_80.hex_7f.Thm_GlobalTheory_Amp_NfMid_herm_XstJ
-- name    : GlobalTheory.Amp.NfMid.herm_XstJ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:17:04.564873+00:00
-- url     : https://prove2.me/theorems/807ffd20-7da7-509b-945f-b93dc2161031
-- title:
--   Nf Mid: herm Xst J
-- statement:
--   The Nf Mid construction uses the herm Xst J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormalFormFlagZeroMiddleInverseMinorOrthogonal.lean#L179-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormalFormFlagZeroMiddleInverseMinorOrthogonal.lean#L179-L195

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

theorem GlobalTheory.Amp.NfMid.herm_XstJ {j : ℕ} (hj : j ≤ r) (v : Fin (2 * r + k + 1) → ℂ) {u : Fin (2 * r + k + 1) → ℂ} (hu : u ∈ XstJ k r j) :
    herm (Hpk k r) v u = ∑ a : Fin j, star (u (esI k r (Fin.castLE hj a))) * v (eI k r (Fin.castLE hj a)) := by sorry
