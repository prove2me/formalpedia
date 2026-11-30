-- Prove2me | Theorems.hex_57.hex_e7.Thm_GlobalTheory_T_eigenspace_rank_one_span
-- name    : GlobalTheory.T.eigenspace_rank_one_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:34:49.058307+00:00
-- url     : https://prove2.me/theorems/57e7e342-11b5-53fc-b9fe-7853648a50f1
-- title:
--   T: eigenspace rank one span
-- statement:
--   The T construction uses the eigenspace rank one span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EigenspaceRankOneSpanStatement.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EigenspaceRankOneSpanStatement.lean#L9-L15

import Mathlib
import Definitions.hex_25.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenspaceRankOneSpan
import Mathlib
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_f7.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenspaceRankOneSpanStatement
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

theorem GlobalTheory.T.eigenspace_rank_one_span : ∀ {O R Λ : Type} [CommRing O] [CommRing R] [AddCommGroup Λ] [Module O Λ] [Module.Finite O Λ]
    [Module.Projective O Λ] (χ : O →+* R) (e : R ⊗[ℤ] O),
    e ∈ eigenSub (baseChangeAction R (Module.toModuleEnd ℤ O : O →+* Module.End ℤ O)) χ →
    eigenSub (baseChangeAction R (Module.toModuleEnd ℤ O : O →+* Module.End ℤ O)) χ ≤ Submodule.span R {e} →
    eigenSub (baseChangeAction R (Module.toModuleEnd ℤ Λ : O →+* Module.End ℤ Λ)) χ
      = LinearMap.range (tensorAction (baseChangeAction R (Module.toModuleEnd ℤ Λ : O →+* Module.End ℤ Λ)) e) := by sorry
