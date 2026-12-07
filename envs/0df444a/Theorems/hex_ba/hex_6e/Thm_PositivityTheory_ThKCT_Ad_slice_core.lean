-- Prove2me | Theorems.hex_ba.hex_6e.Thm_PositivityTheory_ThKCT_Ad_slice_core
-- name    : PositivityTheory.ThKCT.Ad.slice_core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:36:36.29548+00:00
-- url     : https://prove2.me/theorems/ba6e7d7e-3d3c-5d91-a651-f6e3d64a1ba1
-- title:
--   Ad: slice core
-- statement:
--   The Ad construction uses the slice core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/NormLeSum.lean#L27-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/NormLeSum.lean#L27-L188

import Definitions.hex_af.hex_c1.Def_Development_WeilBound_ThetaLifts_SmallCones_SliceAd
import Definitions.hex_b3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmissibleFormAdelicThetaSum
import Definitions.hex_66.hex_de.Def_Development_WeilBound_ThetaLifts_SmallCones_NormLeSum
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField.mixedEmbedding
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.HeisSchA PositivityTheory.ThKCT.Arch PositivityTheory.ThKCT.Ad
open PositivityTheory.ThKCT.Ad
variable {F : Type} [Field F] [NumberField F] {κ κ₁ : Type} [Fintype κ] [Fintype κ₁]
set_option maxHeartbeats 800000

theorem PositivityTheory.ThKCT.Ad.slice_core {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (e : ((κ → AF F) → ℂ) →ₗ[ℂ] (κ₁ → AF F) → ℂ)
    (ei : SInf F κ →L[ℂ] SInf F κ₁) (ef : ((κ → Af F) → ℂ) → (κ₁ → Af F) → ℂ) (h0 : ei ≠ 0)
    (he : ∀ φ ∈ SB (κ → Af F), ef φ ∈ SB _ ∧ ∀ f : SInf F κ, e (pureA F f φ) = pureA F (ei f) (ef φ))
    {m : ℕ} (c ζ : Fin m → (κ → AF F) × (κ → AF F)) (hinv : ∀ j (a : AF F), ∀ Φ ∈ schA F κ, e (schr ψ (a • ζ j) Φ) = e Φ)
    (hp : ∀ i j, (ζ i).1 ⬝ᵥ (c j).2 - (c j).1 ⬝ᵥ (ζ i).2 = if i = j then 1 else 0) {φ : (κ → Af F) → ℂ} (hφ : φ ∈ SB _) :
    ∃ (r : ℕ) (φ₁ : Fin r → (κ₁ → Af F) → ℂ) (C : Set (Fin m → Af F))
      (A : Fin r → (Fin m → AF F) → SInf F κ →L[ℂ] SInf F κ₁),
      (∀ i, φ₁ i ∈ SB _) ∧ IsCompact C ∧ (∀ i f, Continuous fun y => A i y f) ∧
      (∀ y (f : SInf F κ), e (schr ψ (∑ j, y j • c j) (pureA F f φ)) = ∑ i, pureA F (A i y f) (φ₁ i)) ∧
      (∀ i y, (fun j => (y j).2) ∉ C → A i y = 0) ∧
      ∀ (q : Seminorm ℂ (SInf F κ₁)) (N : ℕ), Continuous q → ∃ p : Seminorm ℂ (SInf F κ),
        Continuous p ∧ ∀ i y f, q (A i y f) * (1 + ∑ j, ∑ w : InfinitePlace F, normAtPlace w (evI F (y j))) ^ N ≤ p f := by sorry
