-- Prove2me | Theorems.hex_5e.hex_dd.Thm_GlobalTheory_T_preimage_diagOneGeneralLinearEmbedding_integralGLSet
-- name    : GlobalTheory.T.preimage_diagOneGeneralLinearEmbedding_integralGLSet
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T12:36:20.957138+00:00
-- url     : https://prove2.me/theorems/5edde175-d38b-56b0-88a5-3aac71e98202
-- title:
--   T: preimage diag One General Linear Embedding integral GLSet
-- statement:
--   The T construction uses the preimage diag One General Linear Embedding integral GLSet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PreimageDiagOneGeneralLinearEmbeddingIntegralGLSStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PreimageDiagOneGeneralLinearEmbeddingIntegralGLSStatement.lean#L7-L8

import Mathlib
import Definitions.hex_81.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PreimageDiagOneGeneralLinearEmbeddingIntegralGLS
import Mathlib
import Definitions.hex_56.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormMulApplyLeOne
import Definitions.hex_c8.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PreimageDiagOneGeneralLinearEmbeddingIntegralGLSStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.preimage_diagOneGeneralLinearEmbedding_integralGLSet : ∀ (F : Type) [NormedField F] (r : ℕ), ⇑(GlobalTheory.JR.Step.emb r F) ⁻¹' glO (r + 1) F = glO r F := by sorry
