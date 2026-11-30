-- Prove2me | Theorems.hex_9d.hex_78.Thm_P2M_GlobalTheory_EtC_KummerSplit_res_zero__eb4861cc2875
-- name    : P2M_GlobalTheory_EtC_KummerSplit_res_zero__eb4861cc2875
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:17:24.328036+00:00
-- url     : https://prove2.me/theorems/9d788175-9572-5e1a-8343-c92f15863f50
-- title:
--   P2 M Global Theory Et C Kummer Split res zero  eb4861cc2875: P2 M Global Theory Et C Kummer Split res zero  eb4861cc2875
-- statement:
--   The P2 M Global Theory Et C Kummer Split res zero  eb4861cc2875 construction uses the P2 M Global Theory Et C Kummer Split res zero  eb4861cc2875 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecEqZeroOfLoc.lean#L69-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecEqZeroOfLoc.lean#L69-L70

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_f7.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecEqZeroOfLoc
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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KummerSplit

theorem P2M_GlobalTheory_EtC_KummerSplit_res_zero__eb4861cc2875 {R : Type} [CommRing R] {F : Shv R} {V U : Scheme.{0}} (g : V ⟶ U) :
    Sec.res g (0 : Sec F U) = 0 := by sorry

alias «GlobalTheory».«EtC».«KummerSplit».«res_zero'» := P2M_GlobalTheory_EtC_KummerSplit_res_zero__eb4861cc2875
