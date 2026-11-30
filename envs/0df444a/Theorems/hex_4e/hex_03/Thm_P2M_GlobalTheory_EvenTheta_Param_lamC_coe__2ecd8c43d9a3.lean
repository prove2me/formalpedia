-- Prove2me | Theorems.hex_4e.hex_03.Thm_P2M_GlobalTheory_EvenTheta_Param_lamC_coe__2ecd8c43d9a3
-- name    : P2M_GlobalTheory_EvenTheta_Param_lamC_coe__2ecd8c43d9a3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:24:00.225187+00:00
-- url     : https://prove2.me/theorems/4e030f7b-0aeb-4c28-b09d-a87d04aa58e7
-- title:
--   P2 M Global Theory Even Theta Param lam C coe  2ecd8c43d9a3: P2 M Global Theory Even Theta Param lam C coe  2ecd8c43d9a3
-- statement:
--   The P2 M Global Theory Even Theta Param lam C coe  2ecd8c43d9a3 construction uses the P2 M Global Theory Even Theta Param lam C coe  2ecd8c43d9a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SigmaStarSquareQuotientInModelParameter.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SigmaStarSquareQuotientInModelParameter.lean#L53-L54

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_28.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsWeierstrassPSeriesAndSigmaStarQuotientSeriStatement
import Definitions.hex_a0.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeierstrassPFormalGroupLogUniformisesStatement
import Definitions.hex_43.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsWeierstrassPSeriesStatement
import Definitions.hex_a1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarSquareQuotientInModelParameter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
open GlobalTheory GlobalTheory.EvenTheta GlobalTheory.EvenTheta.Param
open PowerSeries
variable {p : ℕ} [Fact p.Prime]

theorem P2M_GlobalTheory_EvenTheta_Param_lamC_coe__2ecd8c43d9a3 (lam : Qbar →+* ℂ_[p]) (x : Qbar) : lamC lam (x : ℂ) = lam x := by sorry

alias «GlobalTheory».«EvenTheta».«Param».«lamC_coe'» := P2M_GlobalTheory_EvenTheta_Param_lamC_coe__2ecd8c43d9a3
