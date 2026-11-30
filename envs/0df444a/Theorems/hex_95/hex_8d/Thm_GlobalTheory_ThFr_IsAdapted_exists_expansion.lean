-- Prove2me | Theorems.hex_95.hex_8d.Thm_GlobalTheory_ThFr_IsAdapted_exists_expansion
-- name    : GlobalTheory.ThFr.IsAdapted.exists_expansion
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:31:17.791681+00:00
-- url     : https://prove2.me/theorems/958d07fd-ec49-5225-ab21-63d469c7f618
-- title:
--   Is Adapted: exists expansion
-- statement:
--   The Is Adapted construction uses the exists expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/IsHarmonicAndMemMinorSpan.lean#L639-L657
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/IsHarmonicAndMemMinorSpan.lean#L639-L657

import Mathlib
import Definitions.hex_a6.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowCoefficientBounds
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MatRmulUnipMulHeadProj
import Definitions.hex_b7.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsSymplecticCoordinatesAdapted
import Definitions.hex_d3.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsHarmonicAndMemMinorSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {g : ℕ}
variable {q0 : ℕ} (hr : X.p0 + q0 = r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ)
  (idx : Fin g ≃ X.Ψ × Fin r)
variable {X bas} (hs : IsSympl X bas)
include hs
variable {ξ : Fin r → E} {S : Finset (Fin g)} (hA : IsAdapted X bas ξ S)
include hA

theorem GlobalTheory.ThFr.IsAdapted.exists_expansion (hξ : X.IsIso ξ) (n : ℕ) (a b : Fin n → Fin g → ℝ)
    {c : X.Ψ → Fin q0 → ℕ} {c' : X.Ψ → Fin X.p0 → ℕ} {P : Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n)}
    (hH : Harm.IsHarmonic P) (hP : P ∈ GaussGauge.minorSpan (Fin n) c c')
    (hc : ∃ τ, (∃ i : Fin q0, i.val + 1 = q0 ∧ 1 ≤ c τ i) ∨
      ∃ i : Fin X.p0, i.val + 1 = X.p0 ∧ 1 ≤ c' τ i) {x : Frame X.Ψ r} (hx : x ∈ X.dom) :
    ∃ A : (Fin n → Fin g → ℤ) → ℂ, (Summable fun m => ‖A m‖) ∧
      (∀ s : X.Ψ → ℂ, X.flow ξ s x ∈ X.dom →
        HasSum (fun m : Fin n → Fin g → ℤ => A m * cexp (4 * Real.pi * I * ∑ τ,
          (((∑ k, cuspNu X bas ξ fun i => (m k i : ℝ) + a k i) τ : ℝ) : ℂ) * s τ))
          (thFr X hr bas idx n a b P (X.flow ξ s x))) ∧
      ∀ m : Fin n → Fin g → ℤ, (∑ k, cuspNu X bas ξ fun i => (m k i : ℝ) + a k i) = 0 → A m = 0 := by sorry
