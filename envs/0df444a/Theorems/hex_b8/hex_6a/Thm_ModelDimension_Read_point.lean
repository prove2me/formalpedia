-- Prove2me | Theorems.hex_b8.hex_6a.Thm_ModelDimension_Read_point
-- name    : ModelDimension.Read.point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:04:00.513803+00:00
-- url     : https://prove2.me/theorems/b86ad00e-3f12-5aca-ae89-ba7423be7dc3
-- title:
--   Read: point
-- statement:
--   The Read construction uses the point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/AevalRatioForm.lean#L33-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/AevalRatioForm.lean#L33-L87

import Mathlib
import Definitions.hex_06.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormOffSpecializationRing
import Definitions.hex_49.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginGenericFrameBound
import Definitions.hex_f5.hex_7b.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_AevalRatioForm
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_af.hex_0d.Thm_GlobalTheory_GenericIso_GenericRel_point
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocM_Per_Rel_point
import Theorems.hex_58.hex_d9.Thm_GlobalTheory_UT_ProdConv_point
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
noncomputable section
open ModelDimension ModelDimension.Read
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem ModelDimension.Read.point [CharZero Ω] (y : (Σ k, ι k) → Ω) (hb : Birational y) (hy : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0) (B : Finset Ω) :
    ∃ B₂ : Finset Ω, ∀ (A : Subring Ω), (↑B₂ : Set Ω) ⊆ A → (∀ n : ℕ, n ≠ 0 → ((n : Ω))⁻¹ ∈ A) →
      ∀ (𝕜 : Type) [Field 𝕜] [CharZero 𝕜] (ev : A →+* 𝕜), ∃ z ∈ Small.ptsOver 𝕜 (mCoordIdeal y),
        (∀ q, ∃ a : A, z q = ev a) ∧ ∃ (A₂ : Subring Ω) (hle : A₂ ≤ A), (↑B : Set Ω) ⊆ A₂ ∧
          (∀ n : ℕ, n ≠ 0 → ((n : Ω))⁻¹ ∈ A₂) ∧ ∀ x : A₂, Small.HasVal y 0 (x : Ω) z (ev ⟨x, hle x.2⟩) := by sorry
