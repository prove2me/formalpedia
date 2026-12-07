-- Prove2me | Theorems.hex_c9.hex_80.Thm_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_place_good
-- name    : GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker.place_good
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:13:04.094869+00:00
-- url     : https://prove2.me/theorems/c98003ad-0e12-520c-920c-c78ca527de41
-- title:
--   Newform Lift Local Whittaker: place good
-- statement:
--   The Newform Lift Local Whittaker construction uses the place good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLocalWhittaker.lean#L346-L427
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLocalWhittaker.lean#L346-L427

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_93.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLocalWhittaker
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker
open Ad3 Ad3.R

theorem GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker.place_good (hL : Loc2) (hU0 : U0) (hM0 : M0) (hB : B0) {φ : G2 → ℂ} (hφ : Continuous φ)
    {ω : HeckeCharacter ℚ}
    (hW : ∀ x g, Wh φ (uni2 x * g) = (adelicChar ℚ x : ℂ) * Wh φ g)
    (hZ : ∀ (z : Jd) g, Wh φ (dg2 z z * g) = (ω.toIdele z : ℂ) * Wh φ g)
    {v : Pl} {k : ℕ} (hk : 1 ≤ k) {A c : ℂ} (hcn : ‖c‖ = 1)
    (hpure : ∀ α β : ℂ, α + β = A → α * β = c * (pOf v : ℂ) ^ (k - 1) → ‖α‖ = ‖β‖)
    (hun : IsUnramifiedChar (localChar ω v)) (hωv : ((localChar ω v (unifUnit (Qv v)) : ℂˣ) : ℂ) = c)
    (hgood : ∀ g W, LocFn v φ g W → TypeT (A * (((pOf v : ℝ) ^ (1 - (k : ℝ) / 2) : ℝ) : ℂ)) W) :
    ∃ (μ₁ μ₂ : (Qv v)ˣ →* ℂˣ) (φ₀ : (Fin 2 → Qv v) → ℂ), IsUnit1 μ₁ ∧ IsUnit1 μ₂ ∧
      μ₁ * μ₂ = localChar ω v ∧ SB φ₀ ∧ W2 (localAdelicChar ℚ v) μ₁ μ₂ φ₀ 1 = 1 ∧
      (∀ g, finAt v g = 1 → ∀ x h, IsLoc2 v x h →
        Wh φ (g * h) = Wh φ g * W2 (localAdelicChar ℚ v) μ₁ μ₂ φ₀ x) ∧
      IsUnramifiedChar μ₁ ∧ IsUnramifiedChar μ₂ ∧ φ₀ = ind0 ∧
      ∃ α β : ℂˣ, (α : ℂ) + β = A ∧ (α : ℂ) * β = c * (pOf v : ℂ) ^ (k - 1) ∧
        (μ₁ * μ₂⁻¹) (unifUnit (Qv v)) = α / β := by sorry
