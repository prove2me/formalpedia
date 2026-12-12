-- Prove2me | Theorems.hex_5b.hex_21.Thm_GlobalTheory_DomBal_main_matrix
-- name    : GlobalTheory.DomBal.main_matrix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:03:24.49568+00:00
-- url     : https://prove2.me/theorems/5b21e602-0074-5ea0-8fd7-c80d3e9de59f
-- title:
--   Dom Bal: main matrix
-- statement:
--   The Dom Bal construction uses the main matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DominatesLinearFormsOnBalancedFormsCm.lean#L225-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DominatesLinearFormsOnBalancedFormsCm.lean#L225-L354

import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominatesLinearFormsOnBalancedFormsCm
import Theorems.hex_d3.hex_f3.Thm_GlobalTheory_LiftsToDetOne_adjugate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan Matrix Polynomial
open GlobalTheory GlobalTheory.DomBal

theorem GlobalTheory.DomBal.main_matrix {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (hGs : Gᵀ = G)
    (hG : ∀ z : Fin n → ℤ, z ≠ 0 → 0 < ∑ j, ∑ k, z j * z k * G j k)
    (𝓡 : Subalgebra ℤ (Matrix (Fin n) (Fin n) ℤ)) (L M : Matrix (Fin n) (Fin n) ℤ →ₗ[ℤ] ℤ)
    (hL : ∀ A ∈ 𝓡, A ≠ 0 → 0 < L (Aᵀ * G * A)) :
    ∃ C : ℕ, ∀ B : Matrix (Fin n) (Fin n) ℤ, Bᵀ = B → (∀ z : Fin n → ℤ, 0 ≤ ∑ j, ∑ k, z j * z k * B j k) →
      G.adjugate * B ∈ 𝓡 → M B ≤ C * L B := by sorry
