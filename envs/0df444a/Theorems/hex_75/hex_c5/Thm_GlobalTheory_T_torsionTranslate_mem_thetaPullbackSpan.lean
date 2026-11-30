-- Prove2me | Theorems.hex_75.hex_c5.Thm_GlobalTheory_T_torsionTranslate_mem_thetaPullbackSpan
-- name    : GlobalTheory.T.torsionTranslate_mem_thetaPullbackSpan
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:30:00.684104+00:00
-- url     : https://prove2.me/theorems/75c59b0d-32d6-5bcd-aa05-f0279477a2ed
-- title:
--   T: torsion Translate mem theta Pullback Span
-- statement:
--   The T construction uses the torsion Translate mem theta Pullback Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TorsionTranslateMemThetaPullbackSpanStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TorsionTranslateMemThetaPullbackSpanStatement.lean#L11-L12

import Mathlib
import Definitions.hex_ae.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionTranslateMemThetaPullbackSpan
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_PderivIterEqPderivListOfDifferentiableOn
import Definitions.hex_b2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTraceCompatibleTorusEmbeddingStandardTorus
import Definitions.hex_28.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionTranslateMemThetaPullbackSpanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.ThetaConj
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.torsionTranslate_mem_thetaPullbackSpan : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), Crv D cc δ → ∀ (N N' r : ℕ) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E), OnB D b → ∀ F ∈ Tr D (tor0 D cc δ) b, ∀ (t : VC D N N') (m : ℕ), 0 < m → m • t ∈ LaB D (tor0 D cc δ) b → U D (tor0 D cc δ) t F ∈ Tr D (tor0 D cc δ) b := by sorry
