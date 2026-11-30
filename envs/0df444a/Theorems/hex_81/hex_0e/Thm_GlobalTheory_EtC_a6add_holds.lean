-- Prove2me | Theorems.hex_81.hex_0e.Thm_GlobalTheory_EtC_a6add_holds
-- name    : GlobalTheory.EtC.a6add_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T23:04:33.781056+00:00
-- url     : https://prove2.me/theorems/810e20c1-3669-4078-8f4f-24a24f180b3a
-- title:
--   Et C: a6add holds
-- statement:
--   The Et C construction uses the a6add holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernClassKummerClassAdditive.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernClassKummerClassAdditive.lean#L10-L13

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_f7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassTateTwistCocycleUniqueNaturalAddiStatement
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerClassOfUnitCocycleNaturalAdditiveStatement
import Definitions.hex_51.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernClassKummerClassAdditive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.a6add_holds : GlobalTheory.EtC.DivisorAdditivity := by sorry
