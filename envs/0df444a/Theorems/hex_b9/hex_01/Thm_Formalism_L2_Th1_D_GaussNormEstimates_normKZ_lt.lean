-- Prove2me | Theorems.hex_b9.hex_01.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normKZ_lt
-- name    : Formalism.L2.Th1.D.GaussNormEstimates.normKZ_lt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:42:58.907942+00:00
-- url     : https://prove2.me/theorems/b901a81a-4e6f-5ddd-8484-f707e118effe
-- title:
--   Gauss Norm Estimates: norm KZ lt
-- statement:
--   The Gauss Norm Estimates construction uses the norm KZ lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/SqrtInUnramifiedCompletion.lean#L185-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/SqrtInUnramifiedCompletion.lean#L185-L186

import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_b2.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_HomotheticLatticeIntegralS2
import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SqrtInUnramifiedCompletion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.InvariantFactorPaths.G7 (UnrOK)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension omegaK)
open Formalism.L2.Th1.D.GaussNormEstimates
variable {l : ℕ} [hl : Fact l.Prime]

theorem Formalism.L2.Th1.D.GaussNormEstimates.normKZ_lt {a : ℤ} : ‖(a : MaximalUnramifiedExtension l)‖ < 1 ↔ (l : ℤ) ∣ a := by sorry
