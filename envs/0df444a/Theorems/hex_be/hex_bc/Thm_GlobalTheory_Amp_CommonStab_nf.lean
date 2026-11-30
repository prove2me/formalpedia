-- Prove2me | Theorems.hex_be.hex_bc.Thm_GlobalTheory_Amp_CommonStab_nf
-- name    : GlobalTheory.Amp.CommonStab.nf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:09:53.954045+00:00
-- url     : https://prove2.me/theorems/bebcaf5a-bf74-519d-9ac7-b08454b7b6ca
-- title:
--   Common Stab: nf
-- statement:
--   The Common Stab construction uses the nf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CommonStabilizerSetEqRangeNormalForm.lean#L56-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CommonStabilizerSetEqRangeNormalForm.lean#L56-L92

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

theorem GlobalTheory.Amp.CommonStab.nf {hj : j ≤ r} {β : Fin r → ℕ} {c : ℂ} {z z' : Fin (2 * r + k + 1) → ℂ} {G : Mat k r}
    (h : IsNormal0 k r hj β c z z' G) :
    (∀ b : Fin r, b.val < j → ∃ a : Fin r, a.val < j ∧ G (esI k r b) (eI k r a) ≠ 0) ∧
    (∀ a : Fin r, a.val < j → ∃ b : Fin r, b.val < j ∧ G (esI k r b) (eI k r a) ≠ 0) ∧
    (∀ a b : Fin r, a.val < j → b.val < j → G (esI k r b) (eI k r a) ≠ 0 →
      β b = β a ∧ G *ᵥ bvec (eI k r a) = G (esI k r b) (eI k r a) • bvec (esI k r b)) ∧
    (∀ a b a' b' : Fin r, a.val < j → b.val < j → a'.val < j → b'.val < j → G (esI k r b) (eI k r a) ≠ 0 →
      G (esI k r b') (eI k r a') ≠ 0 → β b = β b' → b < b' → a' < a) := by sorry
