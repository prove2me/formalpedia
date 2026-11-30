-- Prove2me | Theorems.hex_57.hex_b5.Thm_GlobalTheory_EtC_KumUnit_res_comp
-- name    : GlobalTheory.EtC.KumUnit.res_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T01:32:25.154595+00:00
-- url     : https://prove2.me/theorems/57b573aa-798e-57c8-a7e2-67d65cef3fe2
-- title:
--   Kum Unit: res comp
-- statement:
--   The Kum Unit construction uses the res comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerConnectingUnitClassEqKummerClass.lean#L87-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerConnectingUnitClassEqKummerClass.lean#L87-L89

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_86.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonSecOfSubsingleton
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerClassOfUnitCocycleNaturalAdditiveStatement
import Definitions.hex_42.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsGlueOfLocallyUniqueStatement
import Definitions.hex_9c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleLocalRootOfUnitOfKummerStatement
import Definitions.hex_f0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerSplittingDifferenceMulRootOfUnityStatement
import Definitions.hex_d4.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerConnectingUnitClassEqKummerClass
import Theorems.hex_e3.hex_52.Thm_GlobalTheory_EtC_ClsSpec_res_comp
import Theorems.hex_5c.hex_94.Thm_GlobalTheory_EtC_KumRoots_res_comp
import Theorems.hex_27.hex_14.Thm_GlobalTheory_EtC_SecGlueLoc_res_comp
import Theorems.hex_7d.hex_5d.Thm_GlobalTheory_EtC_Stair_res_comp
import Theorems.hex_68.hex_3a.Thm_GlobalTheory_EtC_Tens_res_comp
import Theorems.hex_39.hex_db.Thm_GlobalTheory_EtC_TwMulInj_res_comp
import Theorems.hex_da.hex_b3.Thm_GlobalTheory_EtC_TwMulSurj_res_comp
import Theorems.hex_e2.hex_73.Thm_GlobalTheory_TwSec_res_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KumUnit
open GlobalTheory.EtC.CupSpec
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.KumUnit.res_comp {F : Shv R} {W V U : Scheme.{0}} (h : W ⟶ V) (g : V ⟶ U) (y : Sec F U) :
    Sec.res h (Sec.res g y) = Sec.res (h ≫ g) y := by sorry
