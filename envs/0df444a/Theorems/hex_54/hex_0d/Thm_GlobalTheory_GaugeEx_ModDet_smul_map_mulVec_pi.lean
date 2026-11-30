-- Prove2me | Theorems.hex_54.hex_0d.Thm_GlobalTheory_GaugeEx_ModDet_smul_map_mulVec_pi
-- name    : GlobalTheory.GaugeEx.ModDet.smul_map_mulVec_pi
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:20:02.101199+00:00
-- url     : https://prove2.me/theorems/540de6b3-c593-5085-81ab-6aa07d88af71
-- title:
--   Mod Det: smul map mul Vec pi
-- statement:
--   The Mod Det construction uses the smul map mul Vec pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/VectorTupleProductMeasureTwoSidedAction.lean#L100-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/VectorTupleProductMeasureTwoSidedAction.lean#L100-L146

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
variable [T2Space S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]

theorem GlobalTheory.GaugeEx.ModDet.smul_map_mulVec_pi [IsArtinianRing S] [IsReduced S] (ν : Measure S) [ν.IsAddHaarMeasure]
    {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ S) (hM : IsUnit M.det) :
    (modu S M.det : ℝ≥0∞) • Measure.map M.mulVec (Measure.pi fun _ : κ => ν) =
      Measure.pi fun _ : κ => ν := by sorry
