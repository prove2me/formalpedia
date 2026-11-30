-- Prove2me | Theorems.hex_83.hex_e1.Thm_GlobalTheory_AzumayaLocal_corner_eq_smul
-- name    : GlobalTheory.AzumayaLocal.corner_eq_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:13:58.04474+00:00
-- url     : https://prove2.me/theorems/83e10793-86d5-550e-b163-b09ea9d58884
-- title:
--   Azumaya Local: corner eq smul
-- statement:
--   The Azumaya Local construction uses the corner eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AzumayaFreeRankSqEquivMatrixOverLocal.lean#L51-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AzumayaFreeRankSqEquivMatrixOverLocal.lean#L51-L72

import Mathlib
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_76.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsResidueIdempotentStatement
import Definitions.hex_bc.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentLiftAdicCompleteFreeAlgebraStatement
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AzumayaAlgEquivMatrixOfIdempotentStatement
import Definitions.hex_fa.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AzumayaFreeRankSqEquivMatrixOverLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open scoped TensorProduct

theorem GlobalTheory.AzumayaLocal.corner_eq_smul : ∀ (A : Type) [CommRing A] [IsLocalRing A] (Λ : Type) [Ring Λ] [Algebra A Λ] [Module.Finite A Λ] (e : Λ), IsIdempotentElem e → (∀ y : Λ, ∃ c : A, e * y * e - c • e ∈ (IsLocalRing.maximalIdeal A) • (⊤ : Submodule A Λ)) → ∀ y : Λ, ∃ c : A, e * y * e = c • e := by sorry
