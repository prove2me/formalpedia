-- Prove2me | Theorems.hex_81.hex_09.Thm_GlobalTheory_TwoAdicFirst_rhoBase_mem_of_K
-- name    : GlobalTheory.TwoAdicFirst.rhoBase_mem_of_K
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:10:26.924402+00:00
-- url     : https://prove2.me/theorems/8109a151-5498-5270-bf95-1d72857eee18
-- title:
--   Two Adic First: rho Base mem of K
-- statement:
--   The Two Adic First construction uses the rho Base mem of K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FstMemClosureNatCast.lean#L64-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FstMemClosureNatCast.lean#L64-L76

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_44.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationRingIntClosure
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_25.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FstMemClosureNatCast
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory GlobalTheory.TwoAdicFirst
open GlobalTheory.CompletedBasis
variable (D : D7) (lam : Qbar →+* ℂ_[2])

theorem GlobalTheory.TwoAdicFirst.rhoBase_mem_of_K (x : D.host.K) : rhoBase D lam (x : D.host.E) ∈ (algebraMap ℚ_[2] ℂ_[2]).fieldRange := by sorry
