-- Prove2me | Theorems.hex_a3.hex_68.Thm_P2M_GlobalTheory_LevelOneIndep_QL_comb__d957aa0f5153
-- name    : P2M_GlobalTheory_LevelOneIndep_QL_comb__d957aa0f5153
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T04:21:05.060686+00:00
-- url     : https://prove2.me/theorems/a3686952-7a3d-5f4d-a999-be17888b002c
-- title:
--   P2 M Global Theory Level One Indep QL comb  d957aa0f5153: P2 M Global Theory Level One Indep QL comb  d957aa0f5153
-- statement:
--   The P2 M Global Theory Level One Indep QL comb  d957aa0f5153 construction uses the P2 M Global Theory Level One Indep QL comb  d957aa0f5153 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelOneDefectsIndependentModMaximal.lean#L116-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelOneDefectsIndependentModMaximal.lean#L116-L131

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_4d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionFreePDThickeningFrameValuationIntegers
import Definitions.hex_b7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalizationAway
import Definitions.hex_07.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfIntegers
import Definitions.hex_bf.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpPull2Cob1
import Definitions.hex_cc.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmulSucc
import Definitions.hex_bf.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupDualTangentLinearKillsIntegralStatement
import Definitions.hex_08.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstFormalGroupLawNatMultipleEqCoboundarySumStatement
import Definitions.hex_cb.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPowerSeriesFamilyToFractionsFormalGroupLawNatStatement
import Definitions.hex_b7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffSubstOfForallConstantCoeffZeroStatement
import Definitions.hex_2f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualBasisCoordMemMaximalIdealOfForallApplyStatement
import Definitions.hex_b4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQuasiLogarithmBasisReductionThickeningStatement
import Definitions.hex_f8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmTangentVectorsBasisDualLieStatement
import Definitions.hex_ca.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelOneDefectsIndependentModMaximal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelOneIndep

theorem P2M_GlobalTheory_LevelOneIndep_QL_comb__d957aa0f5153 (O E : Type) [CommRing O] [CommRing E] [Algebra O E] (d : ℕ)
    (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) O) (hμ : ∀ i, constantCoeff (μ i) = 0)
    (f g : MvPowerSeries (Fin d) E) (a : O) (hf : QL μ ⊤ f) (hg : QL μ ⊤ g) :
    QL μ ⊤ (f + algebraMap O E a • g) := by sorry

alias «GlobalTheory».«LevelOneIndep».«QL_comb'» := P2M_GlobalTheory_LevelOneIndep_QL_comb__d957aa0f5153
