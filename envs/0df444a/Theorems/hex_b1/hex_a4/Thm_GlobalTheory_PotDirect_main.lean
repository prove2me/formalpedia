-- Prove2me | Theorems.hex_b1.hex_a4.Thm_GlobalTheory_PotDirect_main
-- name    : GlobalTheory.PotDirect.main
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:58:15.5973+00:00
-- url     : https://prove2.me/theorems/b1a442b1-4b74-569e-8baf-c7e6c42e2ae6
-- title:
--   Pot Direct: main
-- statement:
--   The Pot Direct construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TypeFamilyPotentiallyCrystallineCommonTameExtens.lean#L14-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TypeFamilyPotentiallyCrystallineCommonTameExtens.lean#L14-L32

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_31.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixOfStabilizerTrivial
import Definitions.hex_80.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyZeroOfDeRhamCharacter
import Definitions.hex_42.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxUnramifiedSubfieldStableOfNormal
import Definitions.hex_43.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalEqOfMemDpcris
import Definitions.hex_a6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedFamilyPotentiallyCrystallineFrobStableStatement
import Definitions.hex_97.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeFamilyPotentiallyCrystallineCommonTameExtens
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_c2.hex_80.Thm_GlobalTheory_Cyc_IoMap_main
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_33.hex_c0.Thm_GlobalTheory_HWL_TensorWitt_main
import Theorems.hex_34.hex_ca.Thm_GlobalTheory_InertiaChars_main
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_NormPowSubOne_main
import Theorems.hex_87.hex_86.Thm_GlobalTheory_PassPolyPow_main
import Theorems.hex_9f.hex_c4.Thm_GlobalTheory_PassPoly_main
import Theorems.hex_3e.hex_4b.Thm_GlobalTheory_PcRes_main
import Theorems.hex_d4.hex_d2.Thm_GlobalTheory_Per_AinfComplete_main
import Theorems.hex_f1.hex_54.Thm_GlobalTheory_PotExt_main
import Theorems.hex_0b.hex_6e.Thm_GlobalTheory_PotTwist_main
import Theorems.hex_75.hex_f6.Thm_GlobalTheory_SimpStatement_main
import Theorems.hex_6a.hex_22.Thm_GlobalTheory_WittTensorFixed_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
open Formalism.MainNotions.PairedCharacterCondition Polynomial
open Classical
open GlobalTheory GlobalTheory.PotDirect

theorem GlobalTheory.PotDirect.main : StepPotDirect := by sorry
