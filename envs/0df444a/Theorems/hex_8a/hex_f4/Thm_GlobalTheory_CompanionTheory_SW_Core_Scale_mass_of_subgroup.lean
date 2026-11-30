-- Prove2me | Theorems.hex_8a.hex_f4.Thm_GlobalTheory_CompanionTheory_SW_Core_Scale_mass_of_subgroup
-- name    : GlobalTheory.CompanionTheory.SW.Core.Scale.mass_of_subgroup
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:56:05.93618+00:00
-- url     : https://prove2.me/theorems/8af48eb3-764c-5e0d-94c2-82de865fc229
-- title:
--   Scale: mass of subgroup
-- statement:
--   The Scale construction uses the mass of subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/AdelicHaarMeasureScaling.lean#L40-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/AdelicHaarMeasureScaling.lean#L40-L96

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_bc.hex_c2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarMeasureScaling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.Scale
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.SW.Core.Scale.mass_of_subgroup [MeasurableSpace (A F)] [BorelSpace (A F)] (lf : Measure (A F))
    (hlf : lf.IsAddHaarMeasure) (h1 : lf (Oh F) = 1) (H : AddSubgroup (A F))
    (hHo : IsOpen (H : Set (A F))) (hHs : ∀ x ∈ H, x ∈ Oh F) (I : Ideal (𝓞 F))
    (hI : ∀ r : 𝓞 F, r ∈ I ↔ ι r ∈ H) (hI0 : I ≠ ⊥) :
    lf (H : Set (A F)) = ((Ideal.absNorm I : ℝ≥0∞))⁻¹ := by sorry
