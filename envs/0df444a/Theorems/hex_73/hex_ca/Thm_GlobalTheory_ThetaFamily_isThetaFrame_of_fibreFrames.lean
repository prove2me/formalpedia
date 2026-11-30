-- Prove2me | Theorems.hex_73.hex_ca.Thm_GlobalTheory_ThetaFamily_isThetaFrame_of_fibreFrames
-- name    : GlobalTheory.ThetaFamily.isThetaFrame_of_fibreFrames
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:59:43.341846+00:00
-- url     : https://prove2.me/theorems/73cae021-a0f7-5f3a-bb4b-2ad21cb2ee4a
-- title:
--   Theta Family: is Theta Frame of fibre Frames
-- statement:
--   The Theta Family construction uses the is Theta Frame of fibre Frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsFibreFrameOfMemClosure.lean#L168-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsFibreFrameOfMemClosure.lean#L168-L220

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

theorem GlobalTheory.ThetaFamily.isThetaFrame_of_fibreFrames (he : ∀ b ∈ B, ∀ z, e b z ≫ G.hom = y b) (he0 : ∀ b ∈ B, e b 0 = y b ≫ eSec G)
    (holy : IsHolTo B y) (hol : IsHolTo (B ×ˢ Set.univ) (fun bz : (Fin m → ℂ) × (Fin g → ℂ) => e bz.1 bz.2))
    (hd : DifferentiableOn ℂ (fun bz : (Fin m → ℂ) × (Fin g → ℂ) => θ bz.1 bz.2) (B ×ˢ Set.univ))
    (hnz : ∀ b ∈ B, ∀ z, ∃ᶠ w in 𝓝 z, θ b w ≠ 0)
    (hsec : ∀ b₀ ∈ B, ∃ (V : S.Opens) (θ₀ : ∀ j, Γ(G.left, G.hom ⁻¹ᵁ V ⊓ L.L.U j)), ⊤ ≤ y b₀ ⁻¹ᵁ V ∧
      ∀ b ∈ B, ⊤ ≤ y b ⁻¹ᵁ V → SpansFibre L (y b) V θ₀)
    (hT : ∀ b ∈ B, ∃ fr, IsFibreFrame L (y b) (e b) (θ b) fr) : IsThetaFrame L B y e θ := by sorry
