-- Prove2me | Theorems.hex_ca.hex_26.Thm_GlobalTheory_ThetaSplit_subst_zero
-- name    : GlobalTheory.ThetaSplit.subst_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:04:21.146836+00:00
-- url     : https://prove2.me/theorems/ca26679f-47b0-5116-9c72-02185b94a570
-- title:
--   Theta Split: subst zero
-- statement:
--   The Theta Split construction uses the subst zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmThetaValuesVanishAtOddSplitPrime.lean#L135-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmThetaValuesVanishAtOddSplitPrime.lean#L135-L139

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_66.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaPointsIntegralNormConjugateLawsStatement
import Definitions.hex_c0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_CoeffSubstInvMemOfTwoLeOrder
import Definitions.hex_dd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaValuesVanishAtOddSplitPrime
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_9c.hex_7c.Thm_Formalism_L2_Th1_C_FormalGroupJetIntegrality_subst_zero
import Theorems.hex_d0.hex_ab.Thm_Formalism_L2_Th1_D_TorusDerivation_subst_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b4.hex_4e.Thm_GlobalTheory_CMEndo_subst_zero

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
open GlobalTheory GlobalTheory.ThetaSplit
variable {p : ℕ} [Fact p.Prime] (g : GL3Theta.G1 p) {σ : Type*}

theorem GlobalTheory.ThetaSplit.subst_zero {f : PowerSeries ℂ_[p]} (hf : PowerSeries.constantCoeff f = 0) :
    PowerSeries.subst (0 : MvPowerSeries σ ℂ_[p]) f = 0 := by sorry
