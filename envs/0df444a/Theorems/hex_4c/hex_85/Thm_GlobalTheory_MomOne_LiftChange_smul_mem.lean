-- Prove2me | Theorems.hex_4c.hex_85.Thm_GlobalTheory_MomOne_LiftChange_smul_mem
-- name    : GlobalTheory.MomOne.LiftChange.smul_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:55:46.919582+00:00
-- url     : https://prove2.me/theorems/4c851a83-e16e-541e-a8fc-6898f01e7efb
-- title:
--   Lift Change: smul mem
-- statement:
--   The Lift Change construction uses the smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CmThetaOperatorInvariantOfLiftCongrOne.lean#L107-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CmThetaOperatorInvariantOfLiftCongrOne.lean#L107-L119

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

theorem GlobalTheory.MomOne.LiftChange.smul_mem (S : _root_.Formalism.L2.Ker.JMB.Setup g) (hS : S.Ok) {a : ℂ}
    (ha : a ∈ _root_.Formalism.L2.Ker.JMB.OK S.d) {x : Fin g → ℂ} (hx : x ∈ S.La) :
    a • x ∈ S.La := by sorry
