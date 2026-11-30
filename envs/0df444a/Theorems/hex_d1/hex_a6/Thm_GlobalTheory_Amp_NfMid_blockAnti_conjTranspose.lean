-- Prove2me | Theorems.hex_d1.hex_a6.Thm_GlobalTheory_Amp_NfMid_blockAnti_conjTranspose
-- name    : GlobalTheory.Amp.NfMid.blockAnti_conjTranspose
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:10:56.056054+00:00
-- url     : https://prove2.me/theorems/d1a6cd03-4109-5b06-af5a-ee67d61d859f
-- title:
--   Nf Mid: block Anti conj Transpose
-- statement:
--   The Nf Mid construction uses the block Anti conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormalFormFlagZeroMiddleInverseMinorOrthogonal.lean#L105-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormalFormFlagZeroMiddleInverseMinorOrthogonal.lean#L105-L125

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

theorem GlobalTheory.Amp.NfMid.blockAnti_conjTranspose {n : ℕ} {β : Fin n → ℕ} {Z : Matrix (Fin n) (Fin n) ℂ} (h : BlockAnti β Z) :
    BlockAnti β Zᴴ := by sorry
