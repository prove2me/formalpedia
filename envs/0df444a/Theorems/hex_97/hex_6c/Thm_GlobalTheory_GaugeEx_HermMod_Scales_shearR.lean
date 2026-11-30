-- Prove2me | Theorems.hex_97.hex_6c.Thm_GlobalTheory_GaugeEx_HermMod_Scales_shearR
-- name    : GlobalTheory.GaugeEx.HermMod.Scales.shearR
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:55:27.890127+00:00
-- url     : https://prove2.me/theorems/976ce165-93b3-5864-9e8f-095b29e39092
-- title:
--   Scales: shear R
-- statement:
--   The Scales construction uses the shear R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HaarMeasureGramGL2ActionTensor.lean#L54-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HaarMeasureGramGL2ActionTensor.lean#L54-L67

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_28.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarModulusTensorEqModulusNorm
import Definitions.hex_26.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarMeasureGramGL2ActionTensor
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.HermMod
variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

theorem GlobalTheory.GaugeEx.HermMod.Scales.shearR [SecondCountableTopology X] [SecondCountableTopology Y]
    [AddCommGroup X] [IsTopologicalAddGroup X]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] [μ.IsAddRightInvariant]
    {g : Y → X} (hg : Continuous g) :
    Scales (μ.prod ν) (fun p => (p.1 + g p.2, p.2)) 1 := by sorry
