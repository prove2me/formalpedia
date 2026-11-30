-- Prove2me | Theorems.hex_b3.hex_25.Thm_GlobalTheory_GaugeEx_ModDet_tupMeas_eq_map
-- name    : GlobalTheory.GaugeEx.ModDet.tupMeas_eq_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:41:30.880197+00:00
-- url     : https://prove2.me/theorems/b325d1c8-3dd9-52cf-9ade-aa0221cb32e7
-- title:
--   Mod Det: tup Meas eq map
-- statement:
--   The Mod Det construction uses the tup Meas eq map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/VectorTupleProductMeasureTwoSidedAction.lean#L150-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/VectorTupleProductMeasureTwoSidedAction.lean#L150-L166

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_5e.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VectorTupleProductMeasureTwoSidedAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx Matrix
open scoped TensorProduct NNReal ENNReal Pointwise Kronecker
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.ModDet

theorem GlobalTheory.GaugeEx.ModDet.tupMeas_eq_map {S : Type} [MeasurableSpace S] (lam : Measure S) [SigmaFinite lam] (n M : ℕ) :
    tupMeas lam n M = (Measure.pi fun _ : Fin n × Fin M => lam).map Function.curry := by sorry
