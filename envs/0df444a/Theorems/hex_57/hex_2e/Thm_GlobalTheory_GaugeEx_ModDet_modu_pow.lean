-- Prove2me | Theorems.hex_57.hex_2e.Thm_GlobalTheory_GaugeEx_ModDet_modu_pow
-- name    : GlobalTheory.GaugeEx.ModDet.modu_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:41:30.272509+00:00
-- url     : https://prove2.me/theorems/572edf92-7994-57fc-830d-24f7b3ca1bc7
-- title:
--   Mod Det: modu pow
-- statement:
--   The Mod Det construction uses the modu pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/VectorTupleProductMeasureTwoSidedAction.lean#L94-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/VectorTupleProductMeasureTwoSidedAction.lean#L94-L96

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
variable {S : Type} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [LocallyCompactSpace S]

theorem GlobalTheory.GaugeEx.ModDet.modu_pow {a : S} (ha : IsUnit a) (n : ℕ) : modu S (a ^ n) = modu S a ^ n := by sorry
