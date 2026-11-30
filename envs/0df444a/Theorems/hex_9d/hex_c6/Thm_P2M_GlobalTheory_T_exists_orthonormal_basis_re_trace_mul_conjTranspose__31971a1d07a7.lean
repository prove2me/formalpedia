-- Prove2me | Theorems.hex_9d.hex_c6.Thm_P2M_GlobalTheory_T_exists_orthonormal_basis_re_trace_mul_conjTranspose__31971a1d07a7
-- name    : P2M_GlobalTheory_T_exists_orthonormal_basis_re_trace_mul_conjTranspose__31971a1d07a7
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:14:14.890618+00:00
-- url     : https://prove2.me/theorems/9dc6afc3-6642-5d3f-a494-9334bb4171ba
-- title:
--   P2 M Global Theory T exists orthonormal basis re trace mul conj Transpose  31971a1d07a7: P2 M Global Theory T exists orthonormal basis re trace mul conj Transpose  31971a1d07a7
-- statement:
--   The P2 M Global Theory T exists orthonormal basis re trace mul conj Transpose  31971a1d07a7 construction uses the P2 M Global Theory T exists orthonormal basis re trace mul conj Transpose  31971a1d07a7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalBasisReTraceMulConjTransposeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalBasisReTraceMulConjTransposeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_43.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasisReTraceMulConjTranspose
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_09.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasisReTraceMulConjTransposeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_orthonormal_basis_re_trace_mul_conjTranspose__31971a1d07a7 : ∀ (n : ℕ) (U : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)), ∃ (d : ℕ) (E : Fin d → Matrix (Fin n) (Fin n) ℂ), (∀ i k, ((E i * (E k)ᴴ).trace).re = if i = k then 1 else 0) ∧ LinearIndependent ℝ E ∧ U = Submodule.span ℝ (Set.range E) := by sorry

alias «GlobalTheory».«T».«exists_orthonormal_basis_re_trace_mul_conjTranspose'» := P2M_GlobalTheory_T_exists_orthonormal_basis_re_trace_mul_conjTranspose__31971a1d07a7
