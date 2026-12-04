-- Prove2me | Theorems.hex_7a.hex_fc.Thm_GlobalTheory_CompanionTheory_ArchPI_schur_avg
-- name    : GlobalTheory.CompanionTheory.ArchPI.schur_avg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:21:29.537635+00:00
-- url     : https://prove2.me/theorems/7afc9879-c882-5c3a-8d73-7cdb18c3dc88
-- title:
--   Arch PI: schur avg
-- statement:
--   The Arch PI construction uses the schur avg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ArchimedeanPrincipalSeries.lean#L118-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ArchimedeanPrincipalSeries.lean#L118-L156

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_c8.hex_0c.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_FinalAll
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignFrameUnitaryIso
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DenseKFiniteVectorsUnitaryGroupRep
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_d6.hex_1f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ArchimedeanPrincipalSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField
open scoped InnerProductSpace ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ArchPI
open CompanionTheory.Rg.Fl CompanionTheory.D.gk.admitted
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] (μ : Measure K) [IsProbabilityMeasure μ]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {σ : K →* (H →L[ℂ] H)}
variable [μ.IsMulLeftInvariant]

theorem GlobalTheory.CompanionTheory.ArchPI.schur_avg (hiso : ∀ g v, ‖σ g v‖ = ‖v‖) (hc : ∀ v, Continuous fun x => σ x v) (S : Submodule ℂ H)
    [FiniteDimensional ℂ S] (hS0 : S ≠ ⊥) (hS : ∀ k, ∀ x ∈ S, σ k x ∈ S)
    (hirr : ∀ T : Submodule ℂ H, T ≤ S → (∀ k, ∀ x ∈ T, σ k x ∈ T) → T = ⊥ ∨ T = S)
    {s t : H} (hs : s ∈ S) (ht : t ∈ S) :
    (Module.finrank ℂ S : ℂ) • ∫ k, ⟪σ k s, s⟫_ℂ • σ k t ∂μ = ⟪s, t⟫_ℂ • s := by sorry
