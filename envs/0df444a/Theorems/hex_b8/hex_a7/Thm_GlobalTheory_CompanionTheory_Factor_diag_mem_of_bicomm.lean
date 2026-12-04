-- Prove2me | Theorems.hex_b8.hex_a7.Thm_GlobalTheory_CompanionTheory_Factor_diag_mem_of_bicomm
-- name    : GlobalTheory.CompanionTheory.Factor.diag_mem_of_bicomm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:23:45.290734+00:00
-- url     : https://prove2.me/theorems/b8a7c10b-aab5-5a08-bc0d-8c50efef3943
-- title:
--   Factor: diag mem of bicomm
-- statement:
--   The Factor construction uses the diag mem of bicomm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/StandardPolynomialVanishesOnBicommutant.lean#L21-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/StandardPolynomialVanishesOnBicommutant.lean#L21-L51

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_b4.hex_d3.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_FinOfPI
import Definitions.hex_0e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HilbertSchurOfAdjointClosed
import Definitions.hex_95.hex_7d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StandardPolynomialVanishesOnBicommutant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.D.gk.admitted (stdPoly)
open GlobalTheory.AutomorphicL2Unitary
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Factor
open CompanionTheory.D.gk.admitted.FinOfPIAux
variable {G : Type} [Group G] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.Factor.diag_mem_of_bicomm (σ : G →* (H →L[ℂ] H)) (hσ : ∀ g v, ‖σ g v‖ = ‖v‖)
    (C : Submodule ℂ (PiLp 2 (fun _ : ι => H))) (hcl : IsClosed (C : Set (PiLp 2 (fun _ : ι => H))))
    (hC : ∀ g, ∀ z ∈ C, diag (σ g) z ∈ C) (T : H →L[ℂ] H)
    (hT : ∀ S : H →L[ℂ] H, (∀ g, S * σ g = σ g * S) → S * T = T * S)
    (z : PiLp 2 (fun _ : ι => H)) (hz : z ∈ C) :
    diag T z ∈ C := by sorry
