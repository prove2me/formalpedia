-- Prove2me | Theorems.hex_5a.hex_b1.Thm_GlobalTheory_EX_normOne_pair_form
-- name    : GlobalTheory.EX.normOne_pair_form
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:55:07.161751+00:00
-- url     : https://prove2.me/theorems/5ab10fbc-a67c-523b-a398-de563381fa2f
-- title:
--   EX: norm One pair form
-- statement:
--   The EX construction uses the norm One pair form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormPrimesAndLevelPrimeUnconditional.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormPrimesAndLevelPrimeUnconditional.lean#L22-L24

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_50.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ZerosDisc
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_17.hex_94.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeMemAvoidedPrimes
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Definitions.hex_25.hex_54.Def_Development_AutomorphicArithmetic_ShortNorms_Primes
import Definitions.hex_65.hex_9a.Def_Development_AutomorphicArithmetic_ShortNorms_normPrimesN
import Definitions.hex_00.hex_15.Def_Development_AutomorphicArithmetic_ShortNorms_levelPrimeN
import Definitions.hex_39.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormPrimesAndLevelPrimeUnconditional
import Theorems.hex_44.hex_d5.Thm_UpperTheory_T3_levelPrimeN
import Theorems.hex_bf.hex_59.Thm_UpperTheory_T3_normPrimesN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX NumberField
open GlobalTheory GlobalTheory.EX

theorem GlobalTheory.EX.normOne_pair_form {d M p : ℕ} (h : GlobalTheory.Mem.An.NormOne d M p) : GlobalTheory.EX.NormOne d M p := by sorry
