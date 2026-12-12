-- Prove2me | Theorems.hex_8b.hex_0f.Thm_GlobalTheory_ConeGrow_exists_cone_of_large_multiple
-- name    : GlobalTheory.ConeGrow.exists_cone_of_large_multiple
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:51:02.613685+00:00
-- url     : https://prove2.me/theorems/8b0fe16f-337c-5d6e-af85-e1495350c6d1
-- title:
--   Cone Grow: exists cone of large multiple
-- statement:
--   The Cone Grow construction uses the exists cone of large multiple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UniformBoundSupportFunctions.lean#L59-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UniformBoundSupportFunctions.lean#L59-L157

import Mathlib
import Definitions.hex_2b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
import Definitions.hex_87.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntBilinFormToRealMemBalancedPsdCone
import Definitions.hex_df.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformBoundSupportFunctions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.ConeGrow

theorem GlobalTheory.ConeGrow.exists_cone_of_large_multiple : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (φ : InvFun (𝓞 E)) (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X], IsPolFanOn H.bar φ X → ∀ Nmax : ℕ, (∀ (m : ℕ) (ε : Fin m → LinearMap.BilinForm ℤ X), IsCone H.bar φ ε → ∃ (N : ℕ) (ℓ : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ), 0 < N ∧ N ≤ Nmax ∧ (∀ i, (ℓ (ε i) : ℝ) = N * φ.evalZ (ε i)) ∧ (∀ β ∈ balForms H.bar X, (∀ y, 0 ≤ β y y) → N * φ.evalZ β ≤ ℓ β) ∧ ∀ β ∈ balForms H.bar X, (∀ y, 0 ≤ β y y) → N * φ.evalZ β = ℓ β → ∃ (k : ℕ) (c : Fin m → ℕ), 0 < k ∧ k • β = ∑ i, c i • ε i) → ∀ (m : ℕ) (δ : Fin m → LinearMap.BilinForm ℤ X), IsCone H.bar φ δ → ∀ w ∈ balForms H.bar X, (∀ y, 0 ≤ w y y) → ∃ (m' : ℕ) (ε : Fin m' → LinearMap.BilinForm ℤ X), IsCone H.bar φ ε ∧ (∀ j, ∃ (k : ℕ) (c : Fin m' → ℕ), 0 < k ∧ k • δ j = ∑ i, c i • ε i) ∧ ∃ (k : ℕ) (c : Fin m' → ℤ), 0 < k ∧ (k : ℤ) • w = ∑ i, c i • ε i := by sorry
