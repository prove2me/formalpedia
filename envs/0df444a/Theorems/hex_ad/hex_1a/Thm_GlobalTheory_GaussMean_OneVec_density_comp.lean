-- Prove2me | Theorems.hex_ad.hex_1a.Thm_GlobalTheory_GaussMean_OneVec_density_comp
-- name    : GlobalTheory.GaussMean.OneVec.density_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:02:51.102479+00:00
-- url     : https://prove2.me/theorems/ad1a89a9-4fd1-5420-9ef3-6fc9f6ac49e2
-- title:
--   One Vec: density comp
-- statement:
--   The One Vec construction uses the density comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneVectorCcOfSiegelWeil.lean#L49-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneVectorCcOfSiegelWeil.lean#L49-L71

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.OneVec
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
variable {X Y : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
  [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [MeasurableSpace Y] [BorelSpace Y]
omit [IsTopologicalAddGroup X] [IsTopologicalAddGroup Y]

theorem GlobalTheory.GaussMean.OneVec.density_comp {V Z : Type} [MeasurableSpace V] (e : X ≃ₜ+ Y) {μ : Measure V} {ν : Measure X}
    {f : V → Z} {ι : Y → Z} (hι : Function.Injective ι) {f' : V → X} (hf : ∀ v, f v = ι (e (f' v)))
    {B' : Set Y} {B : Set X} (hB : ∀ s ∈ B, e s ∈ B') {Φ : V → ℂ} {g : Y → ℂ}
    (h : IsContDensityOn μ f ι (ν.map e) B' Φ g) : IsContDensityOn μ f' id ν B Φ (fun s => g (e s)) := by sorry
