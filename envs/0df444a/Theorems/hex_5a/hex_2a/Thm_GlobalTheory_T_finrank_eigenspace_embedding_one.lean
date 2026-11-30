-- Prove2me | Theorems.hex_5a.hex_2a.Thm_GlobalTheory_T_finrank_eigenspace_embedding_one
-- name    : GlobalTheory.T.finrank_eigenspace_embedding_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:35:58.681693+00:00
-- url     : https://prove2.me/theorems/5a2a2b7d-87ed-4455-827d-1539eab17370
-- title:
--   T: finrank eigenspace embedding one
-- statement:
--   The T construction uses the finrank eigenspace embedding one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankEigenspaceEmbeddingOneStatement.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankEigenspaceEmbeddingOneStatement.lean#L9-L13

import Mathlib
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankEigenspaceEmbeddingOne
import Mathlib
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_41.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankEigenspaceEmbeddingOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField
open GlobalTheory.EigenSplit
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finrank_eigenspace_embedding_one : ∀ {E V : Type} [Field E] [NumberField E] [CommRing V] [IsDomain V] [ValuationRing V] [CharZero V]
    {ι : Type} [Fintype ι] (σ : ι → 𝓞 E →+* V), Function.Injective σ →
    Fintype.card ι = Module.finrank ℚ E → ∀ i₀ : ι,
    Module.finrank V (eigenSub (baseChangeAction V (Module.toModuleEnd ℤ (𝓞 E) : 𝓞 E →+* Module.End ℤ (𝓞 E))) (σ i₀)) = 1 := by sorry
