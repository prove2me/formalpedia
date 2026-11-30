-- Prove2me | Theorems.hex_b8.hex_25.Thm_GlobalTheory_ThetaConj_qH_add_im
-- name    : GlobalTheory.ThetaConj.qH_add_im
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:59:46.950002+00:00
-- url     : https://prove2.me/theorems/b825b916-dcdc-527c-b20e-b7e7f0ba61be
-- title:
--   Theta Conj: q H add im
-- statement:
--   The Theta Conj construction uses the q H add im property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TwistedTranslateClassInvariantOfMemThetaSpace.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TwistedTranslateClassInvariantOfMemThetaSpace.lean#L25-L32

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_PderivIterEqPderivListOfDifferentiableOn
import Definitions.hex_b2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTraceCompatibleTorusEmbeddingStandardTorus
import Definitions.hex_c2.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistedTranslateClassInvariantOfMemThetaSpace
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
open GlobalTheory GlobalTheory.ThetaConj

theorem GlobalTheory.ThetaConj.qH_add_im (D : D7) (T : Tor D) {N N' : ℕ} (y u : VC D N N') :
    qH D T (y + u) - qH D T y - qH D T u + (Hf D T y u).im = 2 * (Hf D T (w0 D • y) u).im := by sorry
