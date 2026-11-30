-- Prove2me | Theorems.hex_a8.hex_71.Thm_GlobalTheory_ThetaConj_Good_embV_smul
-- name    : GlobalTheory.ThetaConj.Good.embV_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:48:48.730869+00:00
-- url     : https://prove2.me/theorems/a871856b-652b-5160-aafe-df0e38f1e2b9
-- title:
--   Good: emb V smul
-- statement:
--   The Good construction uses the emb V smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsTraceCompatibleTorusEmbeddingStandardTorus.lean#L133-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsTraceCompatibleTorusEmbeddingStandardTorus.lean#L133-L139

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

theorem GlobalTheory.ThetaConj.Good.embV_smul {D : D7} {T : Tor D} (h : Good D T) {N N' : ℕ} (a : D.host.K)
    (A : Matrix (Fin N') (Fin N) D.host.E) :
    embV D T (a • A) = D.host.φ₀ (a : D.host.E) • embV D T A := by sorry
