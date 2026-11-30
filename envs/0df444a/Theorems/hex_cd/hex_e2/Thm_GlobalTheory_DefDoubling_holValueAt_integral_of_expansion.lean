-- Prove2me | Theorems.hex_cd.hex_e2.Thm_GlobalTheory_DefDoubling_holValueAt_integral_of_expansion
-- name    : GlobalTheory.DefDoubling.holValueAt_integral_of_expansion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:36:13.78716+00:00
-- url     : https://prove2.me/theorems/cde25e9d-1d8e-5806-8ffb-1110a12ec5d9
-- title:
--   Def Doubling: hol Value At integral of expansion
-- statement:
--   The Def Doubling construction uses the hol Value At integral of expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolValueAtIntegralOfExpansion.lean#L105-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolValueAtIntegralOfExpansion.lean#L105-L126

import Mathlib
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
import Definitions.hex_f0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolValueAtIntegralOfExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefDoubling
open MeasureTheory Filter Topology Set GlobalTheory.Eis GlobalTheory.Cont GlobalTheory.Doubling GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal NNReal
variable {s₀ : ℂ}

theorem GlobalTheory.DefDoubling.holValueAt_integral_of_expansion {X ι : Type} [MeasurableSpace X] {ν : Measure X} [Fintype ι]
    {Φ : ℂ → X → ℂ} {Ψ : X → ℂ} {c : ι → X → ℂ} {v : ι → ℂ → ℂ} {w : ι → ℂ} {σ : ℝ}
    (hc : ∀ j, Integrable (c j) ν) (hexp : ∀ s : ℂ, σ < s.re → ∀ x, Φ s x = ∑ j, c j x * v j s)
    (hv : ∀ j, HolValueAt (v j) s₀ (w j)) (hΨ : ∀ x, HolValueAt (fun s => Φ s x) s₀ (Ψ x)) :
    (∀ x, Ψ x = ∑ j, c j x * w j) ∧ Integrable Ψ ν ∧ HolValueAt (fun s => ∫ x, Φ s x ∂ν) s₀ (∫ x, Ψ x ∂ν) := by sorry
