-- Prove2me | Theorems.hex_4d.hex_13.Thm_GlobalTheory_MomOne_ThetaDecomp_isTheta_sum
-- name    : GlobalTheory.MomOne.ThetaDecomp.isTheta_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:00:35.687883+00:00
-- url     : https://prove2.me/theorems/4d13b74c-ec7b-4745-970b-6d8c4e407046
-- title:
--   Theta Decomp: is Theta sum
-- statement:
--   The Theta Decomp construction uses the is Theta sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsCmThetaEqSumProdTranslates.lean#L88-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsCmThetaEqSumProdTranslates.lean#L88-L108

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

theorem GlobalTheory.MomOne.ThetaDecomp.isTheta_sum {g : ℕ} (S : Setup g) (hS : S.Ok) (A : AddSubgroup S.La) [Fintype (S.La ⧸ A)]
    (G : (Fin g → ℂ) → ℂ) (hG : ContDiff ℂ ⊤ G) (hA : ∀ l ∈ A, opW S.d S.Hm l G = G) :
    S.IsTheta (fun z => ∑ c : S.La ⧸ A, opW S.d S.Hm (c.out : S.La) G z) := by sorry
