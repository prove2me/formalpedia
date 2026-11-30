-- Prove2me | Theorems.hex_72.hex_cf.Thm_P2M_GlobalTheory_EtC_KumUnit_map_sub__f3ee1544c1dc
-- name    : P2M_GlobalTheory_EtC_KumUnit_map_sub__f3ee1544c1dc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T01:32:13.022893+00:00
-- url     : https://prove2.me/theorems/72cffc10-0b8a-5f32-91e1-519b011847ae
-- title:
--   P2 M Global Theory Et C Kum Unit map sub  f3ee1544c1dc: P2 M Global Theory Et C Kum Unit map sub  f3ee1544c1dc
-- statement:
--   The P2 M Global Theory Et C Kum Unit map sub  f3ee1544c1dc construction uses the P2 M Global Theory Et C Kum Unit map sub  f3ee1544c1dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerConnectingUnitClassEqKummerClass.lean#L97-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerConnectingUnitClassEqKummerClass.lean#L97-L98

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

theorem P2M_GlobalTheory_EtC_KumUnit_map_sub__f3ee1544c1dc {F G : Shv R} (f : F ⟶ G) {U : Scheme.{0}} (a b : Sec F U) : Sec.map f (a - b) = Sec.map f a - Sec.map f b := by sorry

alias «GlobalTheory».«EtC».«KumUnit».«map_sub'» := P2M_GlobalTheory_EtC_KumUnit_map_sub__f3ee1544c1dc
