-- Prove2me | Theorems.hex_7a.hex_ba.Thm_P2M_GlobalTheory_EtC_DescZero_cechDiag___702a70bc3c91
-- name    : P2M_GlobalTheory_EtC_DescZero_cechDiag___702a70bc3c91
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:21:58.580115+00:00
-- url     : https://prove2.me/theorems/7aba408f-816f-54f5-b2e0-9bff790e68b9
-- title:
--   P2 M Global Theory Et C Desc Zero cech Diag   702a70bc3c91: P2 M Global Theory Et C Desc Zero cech Diag   702a70bc3c91
-- statement:
--   The P2 M Global Theory Et C Desc Zero cech Diag   702a70bc3c91 construction uses the P2 M Global Theory Et C Desc Zero cech Diag   702a70bc3c91 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleDescentDegreeZero.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleDescentDegreeZero.lean#L53-L55

import Mathlib
import Definitions.hex_e3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullSpMapComp
import Definitions.hex_f7.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSurjectionCechDescentTateTwistStatement
import Definitions.hex_c4.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainClassesBasicProperties
import Definitions.hex_27.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafBasicProperti
import Definitions.hex_5f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecWidePushoutIsoWidePullbackYoneda
import Definitions.hex_fd.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyPullbackEqZeroOfCechOneCocycle
import Definitions.hex_c7.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleDescentDegreeZero
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex Simplicial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.DescZero

theorem P2M_GlobalTheory_EtC_DescZero_cechDiag___702a70bc3c91 {Y X : Scheme.{0}} (f : Y ⟶ X) :
    (GlobalTheory.CechOne.cechDiag f).app (op ⦋0⦌) ≫ cπ f 0 0 = 𝟙 _ := by sorry

alias «GlobalTheory».«EtC».«DescZero».«cechDiag_π» := P2M_GlobalTheory_EtC_DescZero_cechDiag___702a70bc3c91
