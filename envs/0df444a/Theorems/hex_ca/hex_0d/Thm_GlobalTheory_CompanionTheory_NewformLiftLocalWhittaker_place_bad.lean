-- Prove2me | Theorems.hex_ca.hex_0d.Thm_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_place_bad
-- name    : GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker.place_bad
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:57.353537+00:00
-- url     : https://prove2.me/theorems/ca0ddf48-0a73-5e42-ac5c-d93f24658fab
-- title:
--   Newform Lift Local Whittaker: place bad
-- statement:
--   The Newform Lift Local Whittaker construction uses the place bad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLocalWhittaker.lean#L284-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLocalWhittaker.lean#L284-L332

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

theorem GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker.place_bad (hL : Loc2) (hU1 : U1) (hM1 : M1) (hB : B0) {φ : G2 → ℂ} (hφ : Continuous φ)
    {ω : HeckeCharacter ℚ}
    (hW : ∀ x g, Wh φ (uni2 x * g) = (adelicChar ℚ x : ℂ) * Wh φ g)
    (hZ : ∀ (z : Jd) g, Wh φ (dg2 z z * g) = (ω.toIdele z : ℂ) * Wh φ g)
    {v : Pl} {n : ℕ} {lam : ℂ} (hn : 1 ≤ n) (hc : quasiCharConductor (localChar ω v) = n)
    (hl : ‖lam‖ ^ 2 = (pOf v : ℝ))
    (hbad : ∀ g W, LocFn v φ g W → TypeU (localChar ω v) n lam W) :
    ∃ (μ₁ μ₂ : (Qv v)ˣ →* ℂˣ) (φ₀ : (Fin 2 → Qv v) → ℂ), IsUnit1 μ₁ ∧ IsUnit1 μ₂ ∧
      μ₁ * μ₂ = localChar ω v ∧ SB φ₀ ∧ W2 (localAdelicChar ℚ v) μ₁ μ₂ φ₀ 1 = 1 ∧
      ∀ g, finAt v g = 1 → ∀ x h, IsLoc2 v x h →
        Wh φ (g * h) = Wh φ g * W2 (localAdelicChar ℚ v) μ₁ μ₂ φ₀ x := by sorry
