-- Prove2me | Theorems.hex_c6.hex_f4.Thm_GlobalTheory_FrameSign_prod_factor_eq_one
-- name    : GlobalTheory.FrameSign.prod_factor_eq_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:35:59.937419+00:00
-- url     : https://prove2.me/theorems/c6f46521-7f7d-56b7-88e7-11d54454cea7
-- title:
--   Frame Sign: prod factor eq one
-- statement:
--   The Frame Sign construction uses the prod factor eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/AhFrameFactorEqNegOnePowRiemannForm.lean#L18-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/AhFrameFactorEqNegOnePowRiemannForm.lean#L18-L108

import Mathlib
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
import Definitions.hex_78.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_TripleProductTorusPeriodicBounded
import Definitions.hex_62.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_AhFrameFactorEqNegOnePowRiemannForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree GlobalTheory.EtaForm GlobalTheory.EtaAn GlobalTheory.ArcQ
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FrameSign
open GlobalTheory.AppellHumbertTrivial GlobalTheory.FrameUnits GlobalTheory.CubeValues

theorem GlobalTheory.FrameSign.prod_factor_eq_one {g : ℕ} {Ix K : Type} [Fintype K] {S : Set (Fin g → ℂ)} {R : ℝ}
    (hS : ∀ z, ∃ l ∈ S, ‖z + l‖ ≤ R) {Hm : Matrix (Fin g) (Fin g) ℂ} (hH : Hm.IsHermitian)
    (χ : (Fin g → ℂ) → ℂ) (W : Ix → Set (Fin g → ℂ)) (hWo : ∀ j, IsOpen (W j)) (hWc : ∀ z, ∃ j, z ∈ W j)
    (hWp : ∀ l ∈ S, ∀ j z, z ∈ W j → z + l ∈ W j)
    (fr : Ix → (Fin g → ℂ) → ℂ) (c : Ix → Ix → (Fin g → ℂ) → ℂ)
    (hd : ∀ j, DifferentiableOn ℂ (fr j) (W j)) (hne : ∀ j z, z ∈ W j → fr j z ≠ 0)
    (hc : ∀ j j' z, z ∈ W j → z ∈ W j' → fr j z = c j j' z * fr j' z)
    (hχ : ∀ l ∈ S, ‖χ l‖ = 1)
    (hf : ∀ l ∈ S, ∀ j z, z ∈ W j → fr j z = χ l * Complex.exp (Real.pi * hermForm Hm z l +
      Real.pi / 2 * hermForm Hm l l) * fr j (z + l))
    (ε : K → ℤ) (lam : K → (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)) (hΛ : ∀ l ∈ S, ∀ k, lam k l ∈ S)
    (T : (K → Ix) → (Fin g → ℂ) → ℂ)
    (hTd : ∀ j, DifferentiableOn ℂ (T j) {z | ∀ k, lam k z ∈ W (j k)})
    (hT0 : ∀ j z, (∀ k, lam k z ∈ W (j k)) → T j z ≠ 0)
    (hTc : ∀ j j' z, (∀ k, lam k z ∈ W (j k)) → (∀ k, lam k z ∈ W (j' k)) →
      T j z = (∏ k, c (j k) (j' k) (lam k z) ^ ε k) * T j' z)
    (hTp : ∀ l ∈ S, ∀ j z, T j (z + l) = T j z) :
    ∀ l ∈ S, ∏ k, χ (lam k l) ^ ε k = 1 := by sorry
