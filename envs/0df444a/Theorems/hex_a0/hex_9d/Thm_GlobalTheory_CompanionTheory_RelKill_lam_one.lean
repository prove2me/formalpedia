-- Prove2me | Theorems.hex_a0.hex_9d.Thm_GlobalTheory_CompanionTheory_RelKill_lam_one
-- name    : GlobalTheory.CompanionTheory.RelKill.lam_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:00:10.272433+00:00
-- url     : https://prove2.me/theorems/a09d5386-1d67-5d04-97f9-bfdabaae9681
-- title:
--   Rel Kill: lam one
-- statement:
--   The Rel Kill construction uses the lam one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormConsMul.lean#L259-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormConsMul.lean#L259-L304

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_30.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormConsMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT CrystallineSemistableComparison.Onto
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RelKill
variable {K : Type} [CommRing K]
variable {A : Type} [CommRing A] [Algebra K A]

theorem GlobalTheory.CompanionTheory.RelKill.lam_one (hDW : DWedge) (hDL : DLog) {a : ℕ} {H₂ X₂ H₃ X₃ : Type*} [AddCommGroup H₂] [Module K H₂]
    [AddCommGroup X₂] [Module K X₂] [AddCommGroup H₃] [Module K H₃] [AddCommGroup X₃] [Module K X₃] (hFL : FormLaws)
    (i₂ : H₂ →ₗ[K] X₂) (i₃ : H₃ →ₗ[K] X₃) (e₂ : Om K A a →ₗ[K] X₂) (e₃ : Om K A (a + 1) →ₗ[K] X₃)
    (he₂ : Function.Bijective e₂) (hi₃ : Function.Injective i₃) (I : Ideal A)
    (hr₂ : ∀ ω, e₂ ω ∈ LinearMap.range i₂ ↔ ω ∈ relOm K I a)
    (hr₃ : ∀ ω, e₃ ω ∈ LinearMap.range i₃ ↔ ω ∈ relOm K I (a + 1)) (f : A) (hI : I = Ideal.span {f})
    (hnz : ∀ ω : Om K A (a + 1), f • ω = 0 → ω = 0) (c : ℤ) :
    ∃ l : H₂ →ₗ[K] H₃, ∀ (y : H₂) (ω : Om K A a) (η : Om K A (a + 1)) (w : Om K A a →ₗ[A] Om K A (a + 1)),
      (∀ g₀ (g : Fin a → A), w (form K g₀ g) = form K g₀ (Fin.cons f g)) → i₂ y = e₂ ω → f • η = w ω →
      i₃ (l y) = e₃ (c • η) := by sorry
