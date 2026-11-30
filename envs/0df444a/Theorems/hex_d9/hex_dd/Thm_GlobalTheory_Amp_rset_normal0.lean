-- Prove2me | Theorems.hex_d9.hex_dd.Thm_GlobalTheory_Amp_rset_normal0
-- name    : GlobalTheory.Amp.rset_normal0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:13:19.533057+00:00
-- url     : https://prove2.me/theorems/d9dd4c9f-4928-51cb-b5c4-79960fc3575e
-- title:
--   Amp: rset normal0
-- statement:
--   The Amp construction uses the rset normal0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CommonStabilizerSetEqRangeNormalForm.lean#L371-L389
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CommonStabilizerSetEqRangeNormalForm.lean#L371-L389

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_33.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagZeroMiddleInverseMinorOrthogonalStatement
import Definitions.hex_c3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentLeviRadicalCoordsHomeomorphStatement
import Definitions.hex_7e.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismPropertiesStatement
import Definitions.hex_50.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructureStatement
import Definitions.hex_69.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp
open CommonStab

theorem GlobalTheory.Amp.rset_normal0 : ∀ (k r j : ℕ) (hj : j ≤ r) (z z' : (Fin (2 * r + k + 1) → ℂ)), ∀ (g₀ : Mat k r) (β : Fin r → ℕ) (c : ℂ), inWb k r z → inWb k r z' → 0 < Tz k r z → IsNormal0 k r hj β c z z' g₀ → Rset k r g₀ = Set.range (rEl k r j β) ∧ IsClosedSub k r (Rset k r g₀) := by sorry
