-- Prove2me | Theorems.hex_be.hex_ad.Thm_GlobalTheory_GaugeEx_TailSplit_tprod_split
-- name    : GlobalTheory.GaugeEx.TailSplit.tprod_split
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:43:11.907895+00:00
-- url     : https://prove2.me/theorems/bead814c-1d1b-58ee-bbef-d2d2f30bbd59
-- title:
--   Tail Split: tprod split
-- statement:
--   The Tail Split construction uses the tprod split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RestrictedProductTailSplitFiniteFactors.lean#L10-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RestrictedProductTailSplitFiniteFactors.lean#L10-L35

import Mathlib
import Definitions.hex_ca.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointsFinitePlaceTensorProperties
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictedProductTailSplitFiniteFactors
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
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.TailSplit

theorem GlobalTheory.GaugeEx.TailSplit.tprod_split {ι : Type} (a : ι → ℝ) (ha : Summable fun v => |a v - 1|) (S T S' : Finset ι)
    (h : ∀ v, v ∈ S' ↔ v ∈ S ∨ v ∈ T) (hd : Disjoint S T) :
    ∏' v : {v : ι // v ∉ S}, a v.1 = (∏ v ∈ T, a v) * ∏' v : {v : ι // v ∉ S'}, a v.1 := by sorry
