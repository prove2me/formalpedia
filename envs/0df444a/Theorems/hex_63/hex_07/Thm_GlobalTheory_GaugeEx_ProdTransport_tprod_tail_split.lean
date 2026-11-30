-- Prove2me | Theorems.hex_63.hex_07.Thm_GlobalTheory_GaugeEx_ProdTransport_tprod_tail_split
-- name    : GlobalTheory.GaugeEx.ProdTransport.tprod_tail_split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:13:43.119242+00:00
-- url     : https://prove2.me/theorems/6307d594-6c99-5dd7-bd41-b428506c9507
-- title:
--   Prod Transport: tprod tail split
-- statement:
--   The Prod Transport construction uses the tprod tail split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsRestrictedProductTupleMeasureMapLeftRightActio.lean#L13-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsRestrictedProductTupleMeasureMapLeftRightActio.lean#L13-L31

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_8d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableEmbeddingAdelicTupleLocalComponentsStatement
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointsFinitePlaceTensorPropertiesStatement
import Definitions.hex_c1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRestrictedProductTupleMeasureMapLeftRightActio
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.ProdTransport

theorem GlobalTheory.GaugeEx.ProdTransport.tprod_tail_split {ι : Type*} [DecidableEq ι] (f : ι → ℝ) (hf : Summable fun v => |f v - 1|)
    (S S' : Finset ι) (h : S ⊆ S') :
    ∏' v : {v // v ∉ S}, f v.1 = (∏ v ∈ S' \ S, f v) * ∏' v : {v // v ∉ S'}, f v.1 := by sorry
