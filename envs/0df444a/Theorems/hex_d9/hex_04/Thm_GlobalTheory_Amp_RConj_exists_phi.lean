-- Prove2me | Theorems.hex_d9.hex_04.Thm_GlobalTheory_Amp_RConj_exists_phi
-- name    : GlobalTheory.Amp.RConj.exists_phi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:18:09.31408+00:00
-- url     : https://prove2.me/theorems/d90444d3-f8f4-5d99-b57c-f3e7cf9aeb1f
-- title:
--   RConj: exists phi
-- statement:
--   The RConj construction uses the exists phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MapConjLebesgueCommonStabilizerNormalForm.lean#L846-L940
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MapConjLebesgueCommonStabilizerNormalForm.lean#L846-L940

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_c6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousUpperOff
import Definitions.hex_0a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapConjLebesgueCommonStabilizerNormalForm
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
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.RConj
open GlobalTheory.Amp.Rad GlobalTheory.Amp.USplit
variable {k r : ℕ}

theorem GlobalTheory.Amp.RConj.exists_phi {j : ℕ} {β : Fin r → ℕ} (hβ : ∀ a b : Fin r, β a = β b → (a.val < j ↔ b.val < j))
    (σ : Equiv.Perm (Fin r)) (t : Fin r → ℂ) (s1 : ∀ a, (σ a).val < j ↔ a.val < j) (s2 : ∀ a, β (σ a) = β a)
    (s3 : ∀ a : Fin r, a.val < j → t a ≠ 0)
    (s4 : ∀ a a' : Fin r, a.val < j → a'.val < j → β a = β a' → ‖t a‖ = ‖t a'‖ ∧ (a < a' → σ a' < σ a)) :
    ∃ Φ : (UTin β → ℂ) → (UTin β → ℂ), MeasurePreserving Φ volume volume ∧ ∀ x a b, upperIn β (Φ x) a b =
      (if a.val < j ∧ b.val < j then (star (t a))⁻¹ * star ((upperIn β x)⁻¹ (σ b) (σ a)) * star (t b) else 0) +
        (if j ≤ a.val then upperIn β x a b else 0) := by sorry
