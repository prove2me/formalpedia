-- Prove2me | Theorems.hex_a4.hex_ac.Thm_GlobalTheory_NormSum_PtsMem_inc_injective
-- name    : GlobalTheory.NormSum.PtsMem.inc_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:03:48.622611+00:00
-- url     : https://prove2.me/theorems/a4acfc02-901d-52ec-8877-6bda31a64638
-- title:
--   Pts Mem: inc injective
-- statement:
--   The Pts Mem construction uses the inc injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RationalPointsIntegralPointsMembership.lean#L10-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RationalPointsIntegralPointsMembership.lean#L10-L23

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalPointsIntegralPointsMembership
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
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.PtsMem

theorem GlobalTheory.NormSum.PtsMem.inc_injective (D : D7) : Function.Injective (inc D) := by sorry
