-- Prove2me | Theorems.hex_84.hex_99.Thm_GlobalTheory_MomOne_ThetaDecomp_inOK_of_im
-- name    : GlobalTheory.MomOne.ThetaDecomp.inOK_of_im
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:01:08.089897+00:00
-- url     : https://prove2.me/theorems/849906ee-4e10-4419-a4e2-c2ebd898938c
-- title:
--   Theta Decomp: in OK of im
-- statement:
--   The Theta Decomp construction uses the in OK of im property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsCmThetaEqSumProdTranslates.lean#L39-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsCmThetaEqSumProdTranslates.lean#L39-L50

import Mathlib
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_cf.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OpUConstMul
import Definitions.hex_30.hex_21.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HeisenbergOperatorsOrthogonalFrameCoords
import Definitions.hex_03.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCmThetaEqSumProdTranslates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ThetaDecomp

theorem GlobalTheory.MomOne.ThetaDecomp.inOK_of_im {d : ℕ} (hd : 0 < d) {z : ℂ} {k l : ℤ} (h : (h1 d z 1).im = k) (h' : (h1 d z (wK d)).im = l) :
    InOK d z := by sorry
