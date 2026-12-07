-- Prove2me | Theorems.hex_79.hex_9e.Thm_GlobalTheory_CompanionTheory_SW_SdAny_iff_of_unit
-- name    : GlobalTheory.CompanionTheory.SW.SdAny.iff_of_unit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:06:24.771936+00:00
-- url     : https://prove2.me/theorems/799eae09-318e-5024-a7c8-01e858ce8b9c
-- title:
--   Sd Any: iff of unit
-- statement:
--   The Sd Any construction uses the iff of unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/SelfDualMap.lean#L49-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/SelfDualMap.lean#L49-L79

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_58.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsUnipotentInvariantCompactlySupportedWeight
import Definitions.hex_5e.hex_af.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SelfDualMap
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.SdAny
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
variable [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]

theorem GlobalTheory.CompanionTheory.SW.SdAny.iff_of_unit (ψR : R → ℂ) (lam : Measure R) [SigmaFinite lam] (c : ℝ≥0)
    (B : Matrix Unit Unit R) (hB : B = 1)
    (h : ∀ μ : Measure (Unit → R), SelfDual μ (fun x y => ψR (x ⬝ᵥ (B *ᵥ y))) ↔
      μ = c • Measure.pi fun _ => lam) (ν : Measure R) :
    SelfDual ν (fun s t => ψR (s * t)) ↔ ν = c • lam := by sorry
