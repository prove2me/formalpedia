-- Prove2me | Theorems.hex_da.hex_56.Thm_GlobalTheory_GaussMean_RealDensity_selfDual_map
-- name    : GlobalTheory.GaussMean.RealDensity.selfDual_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:55:34.994151+00:00
-- url     : https://prove2.me/theorems/da56ba40-1309-5537-bbb9-10a6bbe507c9
-- title:
--   Real Density: self Dual map
-- statement:
--   The Real Density construction uses the self Dual map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SelfDualMeasureGaussian.lean#L18-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SelfDualMeasureGaussian.lean#L18-L51

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_22.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianRapidDecay
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_25.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualMeasureRealDiagonalStatement
import Definitions.hex_5e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ComplexCoordinatesMeasurePreservingStatement
import Definitions.hex_0e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianPushforwardDensityStatement
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualMeasureGaussian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.RealDensity

theorem GlobalTheory.GaussMean.RealDensity.selfDual_map {V V' : Type} [AddCommGroup V] [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]
    [IsTopologicalAddGroup V]
    [AddCommGroup V'] [TopologicalSpace V'] [MeasurableSpace V'] [BorelSpace V'] [IsTopologicalAddGroup V']
    (T : V ≃ₜ+ V') {μ : Measure V} {χ : V → V → ℂ} {χ' : V' → V' → ℂ} (h : SelfDual μ χ)
    (hχ : ∀ x y, χ x y = χ' (T x) (T y)) : SelfDual (μ.map T) χ' := by sorry
