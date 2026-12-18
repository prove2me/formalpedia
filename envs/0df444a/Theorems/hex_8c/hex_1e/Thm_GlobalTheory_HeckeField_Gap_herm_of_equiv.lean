-- Prove2me | Theorems.hex_8c.hex_1e.Thm_GlobalTheory_HeckeField_Gap_herm_of_equiv
-- name    : GlobalTheory.HeckeField.Gap.herm_of_equiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T09:34:22.487423+00:00
-- url     : https://prove2.me/theorems/8c1eca9d-b72d-532b-a3c5-b4ccae0f9caa
-- title:
--   Gap: herm of equiv
-- statement:
--   The Gap construction uses the herm of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowEigMemFixedField.lean#L12-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowEigMemFixedField.lean#L12-L49

import Mathlib
import Definitions.hex_4d.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParabolicAtStandardWeylElement
import Definitions.hex_c2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GapHypOfNodes
import Definitions.hex_a4.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DiscreteSeriesUniqueLargeGap
import Definitions.hex_58.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowEigMemFixedField
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeField GlobalTheory.HeckeField.Gap
open Matrix Formalism.MainNotions.S GlobalTheory.Published.HermitianUnique

theorem GlobalTheory.HeckeField.Gap.herm_of_equiv {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {J P P' : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P)
    (hP' : IsUnit P') (hJ : Pᴴ * Formalism.REAL.Jm ε * P = J) (hJ' : P'ᴴ * Formalism.REAL.Jm ε * P' = J)
    {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {σ' : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')} (hσ : IsDS ε lam σ)
    (U : H' ≃ₗᵢ[ℂ] H) (hU : ∀ g ∈ UJset ε, ∀ v, U (σ' g v) = σ g (U v)) :
    ∃ U : H' ≃ₗᵢ[ℂ] H, ∀ g ∈ Formalism.QuantumDeterminants.UH J, ∀ w, U (σ' (P' * g * P'⁻¹) w) = σ (P * g * P⁻¹) (U w) := by sorry
