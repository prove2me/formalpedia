-- Prove2me | Theorems.hex_58.hex_56.Thm_GlobalTheory_KZ_ESFun_jTr
-- name    : GlobalTheory.KZ.ESFun.jTr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:04:52.791102+00:00
-- url     : https://prove2.me/theorems/585606d5-303c-52c6-b247-d69dec398928
-- title:
--   ESFun: j Tr
-- statement:
--   The ESFun construction uses the j Tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EichlerShimuraKummerModularUnit.lean#L87-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EichlerShimuraKummerModularUnit.lean#L87-L87

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalPowerUnitsTowerClosureProperties
import Definitions.hex_c2.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsValuationSubringGaussModularFunctionStatement
import Definitions.hex_66.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerUnitsFiniteModPowersAtLevelStatement
import Definitions.hex_ae.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonLthPowerReductionAlmostAllPrimesStatement
import Definitions.hex_73.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KroneckerHeckeProductInvariantPrincipalLevelStatement
import Definitions.hex_58.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerGaloisActionPreservesGammaLevelStatement
import Definitions.hex_a8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerUnitGroupStableSlashGaloisStatement
import Definitions.hex_3a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KroneckerRatioReducesToConstModValuationStatement
import Definitions.hex_08.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelFunctionsIntermediateFieldStatement
import Definitions.hex_00.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerJInvariantTranscendentalStatement
import Definitions.hex_42.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRootOfUnityCloseOfPowReducesOneStatement
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerShimuraKummerModularUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ESFun

theorem GlobalTheory.KZ.ESFun.jTr : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε), Transcendental Ω X.jK := by sorry
