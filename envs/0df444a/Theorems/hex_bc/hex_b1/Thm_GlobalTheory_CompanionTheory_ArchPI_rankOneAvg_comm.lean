-- Prove2me | Theorems.hex_bc.hex_b1.Thm_GlobalTheory_CompanionTheory_ArchPI_rankOneAvg_comm
-- name    : GlobalTheory.CompanionTheory.ArchPI.rankOneAvg_comm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T17:22:45.065576+00:00
-- url     : https://prove2.me/theorems/bcb106a3-c0ab-5282-a929-90f127754b5e
-- title:
--   Arch PI: rank One Avg comm
-- statement:
--   The Arch PI construction uses the rank One Avg comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ArchimedeanPrincipalSeries.lean#L107-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ArchimedeanPrincipalSeries.lean#L107-L116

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

theorem GlobalTheory.CompanionTheory.ArchPI.rankOneAvg_comm (hiso : ∀ g v, ‖σ g v‖ = ‖v‖) (hc : ∀ v, Continuous fun x => σ x v) {s u : H}
    {B : H →L[ℂ] H} (hB : ∀ x, B x = ∫ k, ⟪σ k s, x⟫_ℂ • σ k u ∂μ) (g : K) (x : H) :
    B (σ g x) = σ g (B x) := by sorry
