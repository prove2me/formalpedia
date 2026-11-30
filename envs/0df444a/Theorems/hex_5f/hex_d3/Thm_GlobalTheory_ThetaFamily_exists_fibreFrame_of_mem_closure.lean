-- Prove2me | Theorems.hex_5f.hex_d3.Thm_GlobalTheory_ThetaFamily_exists_fibreFrame_of_mem_closure
-- name    : GlobalTheory.ThetaFamily.exists_fibreFrame_of_mem_closure
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:59:42.229658+00:00
-- url     : https://prove2.me/theorems/5fd3773f-5e66-5ef8-84d4-4de60737660e
-- title:
--   Theta Family: exists fibre Frame of mem closure
-- statement:
--   The Theta Family construction uses the exists fibre Frame of mem closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsFibreFrameOfMemClosure.lean#L105-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsFibreFrameOfMemClosure.lean#L105-L166

import Mathlib
import Definitions.hex_1c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOfFiniteOfClosedFibres
import Definitions.hex_cc.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsValuesLineFibre
import Definitions.hex_9d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFibreFrameOfMemClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open scoped Topology
open Filter
open GlobalTheory GlobalTheory.ThetaFamily
variable {g m : ℕ} {S : Scheme.{0}} {G : Over S} [GrpObj G] {L : RigLB G}
variable {B : Set (Fin m → ℂ)} {y : (Fin m → ℂ) → (Sp ℂ ⟶ S)} {e : (Fin m → ℂ) → (Fin g → ℂ) → (Sp ℂ ⟶ G.left)}
  {θ : (Fin m → ℂ) → (Fin g → ℂ) → ℂ}

theorem GlobalTheory.ThetaFamily.exists_fibreFrame_of_mem_closure (he : ∀ b ∈ B, ∀ z, e b z ≫ G.hom = y b)
    (hol : IsHolTo (B ×ˢ Set.univ) (fun bz : (Fin m → ℂ) × (Fin g → ℂ) => e bz.1 bz.2))
    (hd : DifferentiableOn ℂ (fun bz : (Fin m → ℂ) × (Fin g → ℂ) => θ bz.1 bz.2) (B ×ˢ Set.univ))
    (hnz : ∀ b ∈ B, ∀ z, ∃ᶠ w in 𝓝 z, θ b w ≠ 0) {b₀ : Fin m → ℂ} (hb₀ : b₀ ∈ B) {V : S.Opens}
    {θ₀ : ∀ j, Γ(G.left, G.hom ⁻¹ᵁ V ⊓ L.L.U j)} (hV₀ : ⊤ ≤ y b₀ ⁻¹ᵁ V)
    (hV : ∀ b ∈ B, ⊤ ≤ y b ⁻¹ᵁ V → SpansFibre L (y b) V θ₀)
    {T : Set (Fin m → ℂ)} (hT : ∀ b ∈ T, ∃ fr, IsFibreFrame L (y b) (e b) (θ b) fr) (hcl : b₀ ∈ closure T)
    {θ' : (Fin g → ℂ) → ℂ} (hnz' : ∀ z, ∃ᶠ w in 𝓝 z, θ' w ≠ 0) {fr' : L.L.ι → (Fin g → ℂ) → ℂ}
    (h' : IsFibreFrame L (y b₀) (e b₀) θ' fr') : ∃ fr, IsFibreFrame L (y b₀) (e b₀) (θ b₀) fr := by sorry
