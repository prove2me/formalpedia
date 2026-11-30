-- Prove2me | Theorems.hex_b6.hex_91.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_common_rep_0b33b857d11b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_common_rep_0b33b857d11b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:10:19.171434+00:00
-- url     : https://prove2.me/theorems/b6915af6-39cd-5426-a635-16684de2e700
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Point Norm common rep 0b33b857d11b: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Point Norm common rep 0b33b857d11b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Point Norm common rep 0b33b857d11b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Point Norm common rep 0b33b857d11b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockPointNorm.lean#L260-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockPointNorm.lean#L260-L284

import Mathlib
import Definitions.hex_5f.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockPointNorm
import Definitions.hex_25.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionPointValue
import Definitions.hex_e3.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLocalRep
import Definitions.hex_a4.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockPointNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockPointNorm
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_common_rep_0b33b857d11b {y : (Σ k, ι k) → Ω} {a : K → ℤ} {n N : ℕ} {v : Fin N → Ω} (x : (Σ k, ι k) → ℂ) (j0 : Fin N)
    (hrep : ∀ j, ∃ (dg dh : K → ℕ) (g h : MRing ι), IsMultiHomog g dg ∧ IsMultiHomog h dh ∧
      (∀ k, (dg k : ℤ) = dh k + n * a k) ∧ aeval y g = v j * aeval y h ∧
      eval x (map (Int.castRingHom ℂ) h) ≠ 0) :
    ∃ (e e' : K → ℕ) (G : Fin N → MRing ι) (H : MRing ι), (∀ j, IsMultiHomog (G j) e) ∧ IsMultiHomog H e' ∧
      (∀ k, (e k : ℤ) = e' k + n * a k) ∧ (∀ j, aeval y (G j) = v j * aeval y H) ∧ aeval x H ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockPointNorm».«common_rep» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_common_rep_0b33b857d11b
