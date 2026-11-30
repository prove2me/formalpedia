-- Prove2me | Theorems.hex_d7.hex_46.Thm_GlobalTheory_Amp_CommonStab_range_subset
-- name    : GlobalTheory.Amp.CommonStab.range_subset
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T09:42:33.930712+00:00
-- url     : https://prove2.me/theorems/d7460469-50b0-42fc-9d26-4c1d02f58cd7
-- title:
--   Common Stab: range subset
-- statement:
--   The Common Stab construction uses the range subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CommonStabilizerSetEqRangeNormalForm.lean#L254-L363
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CommonStabilizerSetEqRangeNormalForm.lean#L254-L363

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
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.CommonStab
variable {k r j : ℕ}

theorem GlobalTheory.Amp.CommonStab.range_subset {hj : j ≤ r} {β : Fin r → ℕ} {c c' : ℂ} {z z' : Fin (2 * r + k + 1) → ℂ} {g : Mat k r}
    (hg : IsUnit g.det) (h0 : IsNormal0 k r hj β c' z' z g) (h : IsNormal0 k r hj β c z z' g⁻¹)
    (hW : ∀ w, inWb k r w → inWb k r (g⁻¹ *ᵥ w)) (hcc : c * c' = 1) :
    Set.range (rEl k r j β) ⊆ Rset k r g := by sorry
