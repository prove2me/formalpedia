-- Prove2me | Theorems.hex_65.hex_9c.Thm_GlobalTheory_MomOne_LiftChange_norm_int
-- name    : GlobalTheory.MomOne.LiftChange.norm_int
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:56:07.840798+00:00
-- url     : https://prove2.me/theorems/659cae17-bea2-4a94-8834-67e680c7f0e1
-- title:
--   Lift Change: norm int
-- statement:
--   The Lift Change construction uses the norm int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CmThetaOperatorInvariantOfLiftCongrOne.lean#L56-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CmThetaOperatorInvariantOfLiftCongrOne.lean#L56-L103

import Mathlib
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_cf.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OpUConstMul
import Definitions.hex_37.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmThetaOperatorInvariantOfLiftCongrOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators ComplexOrder
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.LiftChange
variable {g : ℕ}
open scoped ComplexConjugate BigOperators ComplexOrder
variable {g : ℕ}

theorem GlobalTheory.MomOne.LiftChange.norm_int {d : ℕ} (hd : d % 4 = 3) {eps : ℂ}
    (h : eps ∈ _root_.Formalism.L2.Ker.JMB.OK d) :
    eps ∈ _root_.Formalism.L2.Ker.JMB.Qbar ∧ conj eps ∈ _root_.Formalism.L2.Ker.JMB.Qbar ∧ ∃ N : ℤ, eps * conj eps = N := by sorry
