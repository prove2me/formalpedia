-- Prove2me | Theorems.hex_4b.hex_8c.Thm_GlobalTheory_GaugeEx_PureUniq_isSB_indicator
-- name    : GlobalTheory.GaugeEx.PureUniq.isSB_indicator
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:13:48.899131+00:00
-- url     : https://prove2.me/theorems/4b8c2f91-7276-5064-9e62-1b90847a084a
-- title:
--   Pure Uniq: is SB indicator
-- statement:
--   The Pure Uniq construction uses the is SB indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdelicTupleMeasureExtOfPureTensorIntegrals.lean#L206-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdelicTupleMeasureExtOfPureTensorIntegrals.lean#L206-L217

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_8d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableEmbeddingAdelicTupleLocalComponentsStatement
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointsFinitePlaceTensorPropertiesStatement
import Definitions.hex_61.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicTupleMeasureExtOfPureTensorIntegrals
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
noncomputable section
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.PureUniq

theorem GlobalTheory.GaugeEx.PureUniq.isSB_indicator {V : Type} [TopologicalSpace V] [T2Space V] {K : Set V}
    (hK : IsCompact K ∧ IsOpen K) : IsSB (K.indicator (1 : V → ℂ)) := by sorry
