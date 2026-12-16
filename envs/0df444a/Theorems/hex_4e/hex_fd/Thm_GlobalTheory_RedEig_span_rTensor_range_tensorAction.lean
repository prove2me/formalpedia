-- Prove2me | Theorems.hex_4e.hex_fd.Thm_GlobalTheory_RedEig_span_rTensor_range_tensorAction
-- name    : GlobalTheory.RedEig.span_rTensor_range_tensorAction
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:53:39.491511+00:00
-- url     : https://prove2.me/theorems/4efd6fe0-34f0-59a2-a7cb-dd02c805c595
-- title:
--   Red Eig: span r Tensor range tensor Action
-- statement:
--   The Red Eig construction uses the span r Tensor range tensor Action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpanRTensorRangeTensorAction.lean#L33-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpanRTensorRangeTensorAction.lean#L33-L73

import Mathlib
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsExtendResidue
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_f7.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenspaceRankOneSpanStatement
import Definitions.hex_c6.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RTensorResidueNonzeroOfSplitStatement
import Definitions.hex_41.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankEigenspaceEmbeddingOneStatement
import Definitions.hex_47.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRTensorRangeTensorAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open scoped TensorProduct
open GlobalTheory.EigenSplit GlobalTheory.HTLat GlobalTheory.TotalFrame
open GlobalTheory GlobalTheory.RedEig

theorem GlobalTheory.RedEig.span_rTensor_range_tensorAction {O R k Λ : Type} [CommRing O] [CommRing R] [CommRing k] [AddCommGroup Λ] [Module O Λ]
    (ρ₀ : R →+* k) (e : R ⊗[ℤ] O) :
    Submodule.span k ((ρ₀.toIntAlgHom.toLinearMap.rTensor Λ) ''
      (LinearMap.range (tensorAction (baseChangeAction R (Module.toModuleEnd ℤ Λ : O →+* Module.End ℤ Λ)) e) : Set (R ⊗[ℤ] Λ)))
    = LinearMap.range (tensorAction (baseChangeAction k (Module.toModuleEnd ℤ Λ : O →+* Module.End ℤ Λ))
        (ρ₀.toIntAlgHom.toLinearMap.rTensor O e)) := by sorry
