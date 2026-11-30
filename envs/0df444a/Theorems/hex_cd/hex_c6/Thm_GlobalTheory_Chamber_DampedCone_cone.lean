-- Prove2me | Theorems.hex_cd.hex_c6.Thm_GlobalTheory_Chamber_DampedCone_cone
-- name    : GlobalTheory.Chamber.DampedCone.cone
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:01:54.719381+00:00
-- url     : https://prove2.me/theorems/cdc6bc9c-6bd9-5792-969e-51561c7cf7cb
-- title:
--   Damped Cone: cone
-- statement:
--   The Damped Cone construction uses the cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L49-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L49-L104

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.DampedCone

theorem GlobalTheory.Chamber.DampedCone.cone {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (V : Submodule ℝ (A0 k)) (f g : ι → A0 k) (Z l m : A0 k)
    (hZ : Z ∈ V) (hg : ∀ i, g i ∈ V) (hdim : Fintype.card ι = Module.finrank ℝ V)
    (h0 : ∀ i j, i ≠ j → ⟪f i, g j⟫_ℝ = 0) (h1 : ∀ i, 0 < ⟪f i, g i⟫_ℝ) (hm : ∀ i, 0 < ⟪m, g i⟫_ℝ)
    (F : V → ℂ) (hF : ∀ H : V, (∀ i, 0 < ⟪f i, H - Z⟫_ℝ) → F H = eLC l m H)
    (hF' : ∀ H : V, ¬ (∀ i, 0 < ⟪f i, H - Z⟫_ℝ) → F H = 0) :
    Integrable F ∧ ∫ H, F H = (√(Matrix.gram ℝ g).det : ℝ) *
      (∏ i, -(Complex.I * (⟪l, g i⟫_ℝ : ℝ) - (⟪m, g i⟫_ℝ : ℝ))⁻¹) * eLC l m Z := by sorry
