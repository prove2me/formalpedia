-- Prove2me | Theorems.hex_b0.hex_92.Thm_GlobalTheory_ThetaConj_cjEmb_apply
-- name    : GlobalTheory.ThetaConj.cjEmb_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:31:49.821867+00:00
-- url     : https://prove2.me/theorems/b092d740-6e8f-5d44-80ef-34e9ad031d8c
-- title:
--   Theta Conj: cj Emb apply
-- statement:
--   The Theta Conj construction uses the cj Emb apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsTraceCompatibleTorusEmbeddingStandardTorus.lean#L111-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsTraceCompatibleTorusEmbeddingStandardTorus.lean#L111-L113

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_PderivIterEqPderivListOfDifferentiableOn
import Definitions.hex_b2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTraceCompatibleTorusEmbeddingStandardTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaConj

theorem GlobalTheory.ThetaConj.cjEmb_apply (D : D7) (M : IntermediateField ℚ ℂ) (ρ : M →ₐ[ℚ] ℂ) (h : ∀ τ x, embT D τ x ∈ M)
    (τ : D.what₂.Tau) (x : D.host.E) : cjEmb D M ρ h τ x = cj M ρ (embT D τ x) := by sorry
