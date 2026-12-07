-- Prove2me | Theorems.hex_81.hex_2e.Thm_GlobalTheory_CompanionTheory_SW_SdCoord_iff_of
-- name    : GlobalTheory.CompanionTheory.SW.SdCoord.iff_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:17:15.480982+00:00
-- url     : https://prove2.me/theorems/812e67e4-cbe5-517d-85c7-44e2cc958575
-- title:
--   Sd Coord: iff of
-- statement:
--   The Sd Coord construction uses the iff of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ExistsUnipotentInvariantCompactlySupportedWeight.lean#L55-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ExistsUnipotentInvariantCompactlySupportedWeight.lean#L55-L71

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_4d.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsEqAdelicCharMul
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_df.hex_c7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LinearChangeEulerProductStatement
import Definitions.hex_4c.hex_ee.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SelfdualMeasureTwistBySymmetricAutoStatement
import Definitions.hex_40.hex_bd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SelfDualStandardMeasuresStatement
import Definitions.hex_7d.hex_f3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitProductClosurePropertiesStatement
import Definitions.hex_ed.hex_e2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ArchimedeanSelfdualMeasurePiStatement
import Definitions.hex_23.hex_b3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_NonarchimedeanSelfdualMeasurePiStatement
import Definitions.hex_89.hex_48.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ArchimedeanSelfdualSymmetricFormUniqueStatement
import Definitions.hex_24.hex_8f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_NonarchimedeanSelfdualSymmetricFormUniqueStatement
import Definitions.hex_58.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsUnipotentInvariantCompactlySupportedWeight
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.SdCoord
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  {ι : Type} [Fintype ι] [DecidableEq ι]
variable [LocallyCompactSpace R] [SecondCountableTopology R] [T2Space R] [MeasurableSpace R]
  [BorelSpace R]

theorem GlobalTheory.CompanionTheory.SW.SdCoord.iff_of (ψR : R → ℂ) (M : Matrix ι ι R) (hM : M.IsSymm) (hu : IsUnit M.det)
    (k : Measure R) [SigmaFinite k] (lam : Measure R) [SigmaFinite lam] (c₀ c : ℝ≥0)
    (hk : k = c₀ • lam)
    (h : SelfDual (Measure.pi fun _ : ι => k) (fun x y => ψR (x ⬝ᵥ y)))
    (hc : (Measure.pi fun _ : ι => k).map (fun x => M *ᵥ x) = c • Measure.pi fun _ : ι => k)
    (hU : ∀ μ ν : Measure (ι → R), SelfDual μ (fun x y => ψR (x ⬝ᵥ (M *ᵥ y))) →
      SelfDual ν (fun x y => ψR (x ⬝ᵥ (M *ᵥ y))) → μ = ν)
    (μ : Measure (ι → R)) :
    SelfDual μ (fun x y => ψR (x ⬝ᵥ (M *ᵥ y))) ↔
      μ = ((NNReal.sqrt c)⁻¹ * c₀ ^ Fintype.card ι) • Measure.pi fun _ : ι => lam := by sorry
