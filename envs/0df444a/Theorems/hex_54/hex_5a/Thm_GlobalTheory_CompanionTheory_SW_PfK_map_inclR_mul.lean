-- Prove2me | Theorems.hex_54.hex_5a.Thm_GlobalTheory_CompanionTheory_SW_PfK_map_inclR_mul
-- name    : GlobalTheory.CompanionTheory.SW.PfK.map_inclR_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:14:22.329137+00:00
-- url     : https://prove2.me/theorems/545ab023-0499-5401-bb5f-bcb5ebc1593a
-- title:
--   Pf K: map incl R mul
-- statement:
--   The Pf K construction uses the map incl R mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ScalarMultiplicationEulerProduct.lean#L53-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ScalarMultiplicationEulerProduct.lean#L53-L82

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_df.hex_c7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LinearChangeEulerProductStatement
import Definitions.hex_b5.hex_04.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ScalarMultiplicationEulerProduct
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.PfK
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E]
  (R : Type) [CommRing R] [Algebra F R]
variable [TopologicalSpace R] [IsTopologicalRing R] [SecondCountableTopology R]
  [MeasurableSpace R] [BorelSpace R]

theorem GlobalTheory.CompanionTheory.SW.PfK.map_inclR_mul [Module.Finite F E] {d : ℕ} (b : Module.Basis (Fin d) F E) (t : E) (c : ℝ≥0)
    (h : ∀ μ : Measure (Fin d → R), μ.IsAddHaarMeasure →
      μ.map (fun x => (Algebra.leftMulMatrix b t).map (algebraMap F R) *ᵥ x) = c • μ)
    (μ : Measure (R ⊗[F] E)) (hμ : μ.IsAddHaarMeasure) :
    μ.map (fun y => inclR R t * y) = c • μ := by sorry
