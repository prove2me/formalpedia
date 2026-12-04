-- Prove2me | Theorems.hex_72.hex_67.Thm_GlobalTheory_SW_kern_invariant_symm_pos
-- name    : GlobalTheory.SW.kern_invariant_symm_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:37:11.349887+00:00
-- url     : https://prove2.me/theorems/72675ad6-0f5b-5192-90ce-858c9573fc6d
-- title:
--   SW: kern invariant symm pos
-- statement:
--   The SW construction uses the kern invariant symm pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/KernInvariantSymmPos.lean#L431-L435
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/KernInvariantSymmPos.lean#L431-L435

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivEqSumList
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW

theorem GlobalTheory.SW.kern_invariant_symm_pos : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g q0 : ℕ) (hr : X.p0 + q0 = r) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ) (c : X.Ψ → Fin q0 → ℕ) (c' : X.Ψ → Fin X.p0 → ℕ) (m : ℕ) (P : Fin m → Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n)), Even n → (∀ j, P j ∈ Harm.rowHighest ℂ c c') → (∀ u : X.Ψ → Matrix (Fin r) (Fin r) ℂ, (∀ (τ : X.Ψ) v w, hermC τ.1 X.Gm (u τ *ᵥ v) (u τ *ᵥ w) = hermC τ.1 X.Gm v w) → ∀ x₁ ∈ X.dom, ∀ x₂ ∈ X.dom, kern X hr idx P (X.lmulC u x₁) (X.lmulC u x₂) = kern X hr idx P x₁ x₂) ∧ (∀ x₁ ∈ X.dom, ∀ x₂ ∈ X.dom, kern X hr idx P x₂ x₁ = conj (kern X hr idx P x₁ x₂)) ∧ ((∃ j, P j ≠ 0) → ∀ x₀ : Frame X.Ψ r, (∀ τ : X.Ψ, gram τ.1 X.Gm (mat x₀ τ) = sgnM X) → 0 < (kern X hr idx P x₀ x₀).re) := by sorry
