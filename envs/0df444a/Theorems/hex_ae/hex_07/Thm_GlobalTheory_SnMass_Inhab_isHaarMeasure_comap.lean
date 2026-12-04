-- Prove2me | Theorems.hex_ae.hex_07.Thm_GlobalTheory_SnMass_Inhab_isHaarMeasure_comap
-- name    : GlobalTheory.SnMass.Inhab.isHaarMeasure_comap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:58:29.598126+00:00
-- url     : https://prove2.me/theorems/ae074ef6-e7b5-5851-a6ac-3c7e6fa9a979
-- title:
--   Inhab: is Haar Measure comap
-- statement:
--   The Inhab construction uses the is Haar Measure comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumPlacesEqTrace.lean#L195-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumPlacesEqTrace.lean#L195-L232

import Mathlib
import Definitions.hex_09.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MemConfTOfDetNeZero
import Definitions.hex_d6.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsUnitaryAdelicVolumeMeasure
import Definitions.hex_ac.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FundamentalDomainUnitaryAdelicExistsMeasureEq
import Definitions.hex_bc.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueIsStdChar
import Definitions.hex_00.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_OneAddZeta21PowSevenAddPowFourteenEqZero
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c0.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanEqTopOfSelfDual
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_77.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumPlacesEqTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants GlobalTheory.SgAlg GlobalTheory.SgGlob
open Formalism.MainNotions.S (IsHaarOn)
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.Inhab

theorem GlobalTheory.SnMass.Inhab.isHaarMeasure_comap {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] [MeasurableSpace X] {φ : G → X}
    (hφ : MeasurableEmbedding φ) (μ : Measure X) [SigmaFinite μ] (h0 : μ ≠ 0) (hc : μ (Set.range φ)ᶜ = 0)
    (hT : ∀ g, ∃ T : X → X, Measurable T ∧ Function.Injective T ∧ μ.map T = μ ∧ ∀ u, T (φ u) = φ (g * u)) :
    (μ.comap φ).IsHaarMeasure ∧ (μ.comap φ).map φ = μ := by sorry
