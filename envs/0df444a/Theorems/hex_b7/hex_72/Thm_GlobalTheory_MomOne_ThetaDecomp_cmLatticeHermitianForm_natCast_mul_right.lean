-- Prove2me | Theorems.hex_b7.hex_72.Thm_GlobalTheory_MomOne_ThetaDecomp_cmLatticeHermitianForm_natCast_mul_right
-- name    : GlobalTheory.MomOne.ThetaDecomp.cmLatticeHermitianForm_natCast_mul_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:00:58.196017+00:00
-- url     : https://prove2.me/theorems/b7729de3-ba48-4bd0-91eb-f0f1eafa36a6
-- title:
--   Theta Decomp: cm Lattice Hermitian Form nat Cast mul right
-- statement:
--   The Theta Decomp construction uses the cm Lattice Hermitian Form nat Cast mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsCmThetaEqSumProdTranslates.lean#L85-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsCmThetaEqSumProdTranslates.lean#L85-L86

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

theorem GlobalTheory.MomOne.ThetaDecomp.cmLatticeHermitianForm_natCast_mul_right (d n : ℕ) (z w : ℂ) : h1 d z ((n : ℂ) * w) = n * h1 d z w := by sorry
