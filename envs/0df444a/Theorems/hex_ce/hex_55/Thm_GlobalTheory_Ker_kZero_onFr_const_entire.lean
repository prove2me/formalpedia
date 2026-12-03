-- Prove2me | Theorems.hex_ce.hex_55.Thm_GlobalTheory_Ker_kZero_onFr_const_entire
-- name    : GlobalTheory.Ker.kZero_onFr_const_entire
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:21:54.761676+00:00
-- url     : https://prove2.me/theorems/ce550214-0ea8-5252-a3d6-b9a4a797d36c
-- title:
--   Ker: k Zero on Fr const entire
-- statement:
--   The Ker construction uses the k Zero on Fr const entire property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/KZeroOnFrConstEntire.lean#L34-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/KZeroOnFrConstEntire.lean#L34-L52

import Mathlib
import Definitions.hex_ab.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_Fischer
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
import Definitions.hex_b4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MeasurePreservingMulLeft
import Definitions.hex_8a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KZeroOnFrConstEntire
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.Ker

theorem GlobalTheory.Ker.kZero_onFr_const_entire : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g q0 : ℕ) (hr : X.p0 + q0 = r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → (∃ κ : ℝ, 0 < κ ∧ ∀ x : Frame X.Ψ r, IsONFr X x → x ∈ X.dom ∧ kZero X idx x x (0 : Fin n → Fin g → ℂ) 0 = κ) ∧ ∀ x₁ ∈ X.dom, ∀ x₂ ∈ X.dom, Differentiable ℂ (fun p : (Fin n → Fin g → ℂ) × (Fin n → Fin g → ℂ) => kZero X idx x₁ x₂ p.1 p.2) := by sorry
