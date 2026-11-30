-- Prove2me | Theorems.hex_49.hex_00.Thm_GlobalTheory_EigenSplit_eigenSub_toModuleEnd_eq_span
-- name    : GlobalTheory.EigenSplit.eigenSub_toModuleEnd_eq_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:25:09.492796+00:00
-- url     : https://prove2.me/theorems/4900973e-6b9d-5efe-8814-9b28e540ddd3
-- title:
--   Eigen Split: eigen Sub to Module End eq span
-- statement:
--   The Eigen Split construction uses the eigen Sub to Module End eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankEigenspaceEmbeddingOne.lean#L39-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankEigenspaceEmbeddingOne.lean#L39-L50

import Mathlib
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankEigenspaceEmbeddingOne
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
open GlobalTheory
open GlobalTheory.EigenSplit
variable {E : Type} [Field E] [NumberField E] {K : Type} [CommRing K]
variable {ι : Type} [DecidableEq ι] {τ : ι → 𝓞 E →+* K}

theorem GlobalTheory.EigenSplit.eigenSub_toModuleEnd_eq_span (h : IsSplitting τ) (i : ι) :
    eigenSub (baseChangeAction K (Module.toModuleEnd ℤ (𝓞 E) : 𝓞 E →+* Module.End ℤ (𝓞 E)))
      (τ i) = Submodule.span K {idem h i} := by sorry
