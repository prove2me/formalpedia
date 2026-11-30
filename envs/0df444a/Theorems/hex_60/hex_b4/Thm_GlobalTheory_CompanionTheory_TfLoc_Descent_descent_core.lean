-- Prove2me | Theorems.hex_60.hex_b4.Thm_GlobalTheory_CompanionTheory_TfLoc_Descent_descent_core
-- name    : GlobalTheory.CompanionTheory.TfLoc.Descent.descent_core
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:17:31.644652+00:00
-- url     : https://prove2.me/theorems/60b4b1db-455d-4882-ba2b-ecc2dcbc8e65
-- title:
--   Descent: descent core
-- statement:
--   The Descent construction uses the descent core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeThirdProperty.lean#L144-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeThirdProperty.lean#L144-L246

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_53.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedExtensionIntegralBasis
import Definitions.hex_44.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeThirdProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TfLoc GlobalTheory.CompanionTheory.TfLoc.Descent

theorem GlobalTheory.CompanionTheory.TfLoc.Descent.descent_core {k E : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [Field E] [ValuativeRel E] [Algebra k E]
    [FiniteDimensional k E] [IsGalois k E] {n ℓ : ℕ} (σ : E ≃ₐ[k] E)
    (hσ : ∀ τ : E ≃ₐ[k] E, τ ∈ Subgroup.zpowers σ)
    (hint : ∀ x ∈ intO E, σ x ∈ intO E)
    (hkE : ∀ a ∈ intO k, algebraMap k E a ∈ intO E)
    (hℓ0 : 0 < ℓ) (hℓ : σ ^ ℓ = 1) (x y : Fin ℓ → E)
    (hxy : ∀ i, x i ∈ intO E ∧ y i ∈ intO E)
    (hd : ∀ j < ℓ, ∑ i, x i * (σ ^ j) (y i) = if j = 0 then 1 else 0)
    (g : GL (Fin n) E) (hg : g⁻¹ * sigmaGL σ g ∈ unitGL (n := Fin n) E) :
    ∃ y : GL (Fin n) k, (incl y)⁻¹ * g ∈ unitGL (n := Fin n) E := by sorry
