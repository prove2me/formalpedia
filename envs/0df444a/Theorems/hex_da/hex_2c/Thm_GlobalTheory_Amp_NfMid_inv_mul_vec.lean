-- Prove2me | Theorems.hex_da.hex_2c.Thm_GlobalTheory_Amp_NfMid_inv_mul_vec
-- name    : GlobalTheory.Amp.NfMid.inv_mul_vec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:11:04.465705+00:00
-- url     : https://prove2.me/theorems/da2cbb1f-92dd-5288-8751-f54ba8f4eed7
-- title:
--   Nf Mid: inv mul vec
-- statement:
--   The Nf Mid construction uses the inv mul vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormalFormFlagZeroMiddleInverseMinorOrthogonal.lean#L72-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormalFormFlagZeroMiddleInverseMinorOrthogonal.lean#L72-L73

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

theorem GlobalTheory.Amp.NfMid.inv_mul_vec {g : Mat k r} (hg : g ∈ GG k r) (v : Fin (2 * r + k + 1) → ℂ) : g⁻¹ *ᵥ (g *ᵥ v) = v := by sorry
