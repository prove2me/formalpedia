-- Prove2me | Theorems.hex_8b.hex_d3.Thm_P2M_GlobalTheory_EtC_ConeTgt_cls_eq__0cf0899d28eb
-- name    : P2M_GlobalTheory_EtC_ConeTgt_cls_eq__0cf0899d28eb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:51:57.579647+00:00
-- url     : https://prove2.me/theorems/8bd32555-a67a-537c-8806-d25ccaa4b81b
-- title:
--   P2 M Global Theory Et C Cone Tgt cls eq  0cf0899d28eb: P2 M Global Theory Et C Cone Tgt cls eq  0cf0899d28eb
-- statement:
--   The P2 M Global Theory Et C Cone Tgt cls eq  0cf0899d28eb construction uses the P2 M Global Theory Et C Cone Tgt cls eq  0cf0899d28eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HypercohomologyMappingConeSecondVariableExact.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HypercohomologyMappingConeSecondVariableExact.lean#L11-L16

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_4a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyMappingConeSecondVariableExact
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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ConeTgt
variable {R : Type} [CommRing R]

theorem P2M_GlobalTheory_EtC_ConeTgt_cls_eq__0cf0899d28eb {K I : Cx R} {n : ℤ} (x y : Cocycle K I n) (m : ℤ) (hm : m + 1 = n) (β : Cochain K I m)
    (h : (x : Cochain K I n) = (y : Cochain K I n) + δ m n β) :
    CohomologyClass.mk x = CohomologyClass.mk y := by sorry

alias «GlobalTheory».«EtC».«ConeTgt».«cls_eq'» := P2M_GlobalTheory_EtC_ConeTgt_cls_eq__0cf0899d28eb
