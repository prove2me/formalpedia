-- Prove2me | Theorems.hex_9b.hex_98.Thm_PositivityTheory_SiegelWeilFormula_AStep_lawSep
-- name    : PositivityTheory.SiegelWeilFormula.AStep.lawSep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:27:44.04829+00:00
-- url     : https://prove2.me/theorems/9b98e329-12ff-5bfa-b543-abe3bec52a50
-- title:
--   AStep: law Sep
-- statement:
--   The AStep construction uses the law Sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicDilations/IsExtAtOfDiff.lean#L132-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicDilations/IsExtAtOfDiff.lean#L132-L189

import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Definitions.hex_85.hex_89.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicDilations_IsExtAtOfDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology GlobalTheory.Cont
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.AStep

theorem PositivityTheory.SiegelWeilFormula.AStep.lawSep (U : Set ℂ) (p : Polynomial ℂ) (t : ℝ) (s₀ : ℂ) (j : ℕ) (a a' c₁ c₁' c₂ c₂' : ℂ → ℂ) (v v' α β : ℂ)
    (hU : IsOpen U) (hR : IsRightDomain U) (hs : s₀ ∈ U) (hp : p ≠ 0) (hj : j ≤ p.rootMultiplicity s₀)
    (ha : DifferentiableOn ℂ a U) (ha' : DifferentiableOn ℂ a' U)
    (hlo : ∀ i < j, iteratedDeriv i a s₀ = 0) (hlo' : ∀ i < j, iteratedDeriv i a' s₀ = 0)
    (he : ∀ z : ℂ, t < z.re → a z = p.eval z * (c₁ z + c₂ z)) (he' : ∀ z : ℂ, t < z.re → a' z = p.eval z * (c₁' z + c₂' z))
    (hv : HolValueAt c₁ s₀ v) (hv' : HolValueAt c₁' s₀ v')
    (hl : ∀ z : ℂ, t < z.re → c₂' z = Complex.exp (α + β * z) * c₂ z) :
    iteratedDeriv j a' s₀ - iteratedDeriv j (fun z => p.eval z) s₀ * v' =
      Complex.exp (α + β * s₀) * (iteratedDeriv j a s₀ - iteratedDeriv j (fun z => p.eval z) s₀ * v) := by sorry
