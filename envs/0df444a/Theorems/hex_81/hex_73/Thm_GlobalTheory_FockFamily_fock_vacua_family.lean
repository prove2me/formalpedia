-- Prove2me | Theorems.hex_81.hex_73.Thm_GlobalTheory_FockFamily_fock_vacua_family
-- name    : GlobalTheory.FockFamily.fock_vacua_family
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:24:16.672636+00:00
-- url     : https://prove2.me/theorems/81730a00-c821-5669-b218-84660685bf79
-- title:
--   Fock Family: fock vacua family
-- statement:
--   The Fock Family construction uses the fock vacua family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockVacuaSmoothFamilyComplexGaussians.lean#L16-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockVacuaSmoothFamilyComplexGaussians.lean#L16-L38

import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_a5.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockFormApply
import Definitions.hex_05.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtDiagSumProdPairingStatement
import Definitions.hex_9b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnitUpperRightBlockOfHeisenbergDerivativeSolutStatement
import Definitions.hex_5d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqExpFockGaussianFormOfHeisenbergDerivativeEqStatement
import Definitions.hex_48.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContDiffProdLinearMapUpperRightLowerRightBlocksStatement
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContDiffFockGaussianFormOfLinearMapFamilyStatement
import Definitions.hex_34.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzGaussianFormReNegStatement
import Definitions.hex_e6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UniformlyNegDefiniteNearOfContinuousQuadFormFamiStatement
import Definitions.hex_ab.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVacuaSmoothFamilyComplexGaussians
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.FockFamily

theorem GlobalTheory.FockFamily.fock_vacua_family : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ), (∀ q, (∀ x, β x q = 0) → q = 0) →
    ∀ J : ℝ → (V × V) →ₗ[ℝ] (V × V), (∀ w, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun t => J t w) → (∀ t w, J t (J t w) = -w) →
    (∀ t, ∃ g : SchwartzMap V ℂ, g ≠ 0 ∧ ∀ w x, GlobalTheory.GaussLine.dHeis β (J t w) ⇑g x = Complex.I * GlobalTheory.GaussLine.dHeis β w ⇑g x) →
    ∃ M : ℝ → V →ₗ[ℝ] V →ₗ[ℝ] ℂ, (∀ x y, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun t => M t x y) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × V => M p.1 p.2 p.2) ∧
      (∀ t₀ : ℝ, ∃ ε > 0, ∀ᶠ t in nhds t₀, ∀ x, (M t x x).re ≤ -(ε * ‖x‖ ^ 2)) ∧
      (∀ t (g : SchwartzMap V ℂ), (∀ w x, GlobalTheory.GaussLine.dHeis β (J t w) ⇑g x = Complex.I * GlobalTheory.GaussLine.dHeis β w ⇑g x) →
        ∀ x, g x = g 0 * Complex.exp (M t x x)) ∧
      ∃ (n : ℕ) (qs qs' : Fin n → V) (cs : Fin n → ℂ), ∀ x,
        HasDerivAt (fun t => M t x x) (∑ i, cs i * (β x (qs i) : ℂ) * (β x (qs' i) : ℂ)) 0 := by sorry
