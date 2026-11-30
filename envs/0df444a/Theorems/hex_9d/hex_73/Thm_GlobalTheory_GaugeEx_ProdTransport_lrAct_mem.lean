-- Prove2me | Theorems.hex_9d.hex_73.Thm_GlobalTheory_GaugeEx_ProdTransport_lrAct_mem
-- name    : GlobalTheory.GaugeEx.ProdTransport.lrAct_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:13:47.887278+00:00
-- url     : https://prove2.me/theorems/9d735dca-ab81-5af7-ba34-1057a268bcae
-- title:
--   Prod Transport: lr Act mem
-- statement:
--   The Prod Transport construction uses the lr Act mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsRestrictedProductTupleMeasureMapLeftRightActio.lean#L168-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsRestrictedProductTupleMeasureMapLeftRightActio.lean#L168-L173

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_8d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableEmbeddingAdelicTupleLocalComponentsStatement
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointsFinitePlaceTensorPropertiesStatement
import Definitions.hex_c1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRestrictedProductTupleMeasureMapLeftRightActio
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
variable {S : Type} [CommRing S] {n M : ℕ}

theorem GlobalTheory.GaugeEx.ProdTransport.lrAct_mem (A : AddSubmonoid S) (hA : ∀ y ∈ A, ∀ z ∈ A, y * z ∈ A)
    (g : Matrix (Fin M) (Fin M) S) (γ : Matrix (Fin n) (Fin n) S) (hg : ∀ i j, g i j ∈ A)
    (hγ : ∀ i j, γ i j ∈ A) (X : Fin n → Fin M → S) (hX : ∀ a i, X a i ∈ A) (a : Fin n) (i : Fin M) :
    lrAct g γ X a i ∈ A := by sorry
