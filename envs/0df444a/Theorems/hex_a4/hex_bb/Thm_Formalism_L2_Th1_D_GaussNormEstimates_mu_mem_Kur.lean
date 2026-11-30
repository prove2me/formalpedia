-- Prove2me | Theorems.hex_a4.hex_bb.Thm_Formalism_L2_Th1_D_GaussNormEstimates_mu_mem_Kur
-- name    : Formalism.L2.Th1.D.GaussNormEstimates.mu_mem_Kur
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:08:14.242669+00:00
-- url     : https://prove2.me/theorems/a4bb036e-f15e-55e2-9626-f973dc78bc54
-- title:
--   Gauss Norm Estimates: mu mem Kur
-- statement:
--   The Gauss Norm Estimates construction uses the mu mem Kur property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/SqrtInUnramifiedCompletion.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/SqrtInUnramifiedCompletion.lean#L40-L41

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

theorem Formalism.L2.Th1.D.GaussNormEstimates.mu_mem_Kur {z : ℂ_[l]} {n : ℕ} (hn : 0 < n) (hln : ¬ l ∣ n) (h : z ^ n = 1) : z ∈ MaximalUnramifiedExtension l := by sorry
