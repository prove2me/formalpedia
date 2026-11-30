-- Prove2me | Theorems.hex_6b.hex_b6.Thm_GlobalTheory_CurvRemainder_remainder_bound
-- name    : GlobalTheory.CurvRemainder.remainder_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:40:34.111058+00:00
-- url     : https://prove2.me/theorems/6bb62338-888e-432e-8933-8eb25505645c
-- title:
--   Curv Remainder: remainder bound
-- statement:
--   The Curv Remainder construction uses the remainder bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedFormDichotomy.lean#L139-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedFormDichotomy.lean#L139-L260

import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormDichotomy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CurvRemainder
open ComplexConjugate
variable {n : Type} [Fintype n]

theorem GlobalTheory.CurvRemainder.remainder_bound : ∀ {n : Type} [Fintype n] {P₀ P : Matrix n n ℂ} {σ ρ N C₂ K : ℝ} {d ℓ : ℂ} {v X Y : n → ℂ}, P₀.PosDef → P.PosDef → 0 ≤ σ → σ ≤ 1 → 0 < ρ → 0 ≤ N → ℓ.im = 0 → ρ * (form P₀ v v).re ≤ (form P v v).re → ρ * (form P v v).re ≤ (form P₀ v v).re → gnorm P₀ Y ≤ C₂ * N * gnorm P₀ v → (∀ w, form (((1 - σ : ℝ) : ℂ) • P₀ + (σ : ℂ) • P) X w = (σ : ℂ) * form P Y w + d * (form P v w - form P₀ v w)) → ((d = 0 ∧ ℓ.re = 0) ∨ (σ < 1 ∧ ‖d‖ ≤ K * (1 - σ) * N ∧ ‖d‖ ^ 2 ≤ K * N ^ 2 * σ * (σ + ρ * (1 - σ)) ∧ |ℓ.re| ≤ K * N ^ 2 * (σ + ρ * (1 - σ)) ∧ |ℓ.re| ≤ K * N ^ 2 * (1 - σ))) → |((form P₀ v v - form P v v) * ℓ - 2 * ((d * starRingEnd ℂ (form P Y v)).re : ℂ) + form (((1 - σ : ℝ) : ℂ) • P₀ + (σ : ℂ) • P) X X - (σ : ℂ) * form P Y Y).re| ≤ (2 * C₂ ^ 2 + 4 * |K| + 3 * K ^ 2) * N ^ 2 * ((1 - σ) * (form P₀ v v).re + σ * (form P v v).re) := by sorry
