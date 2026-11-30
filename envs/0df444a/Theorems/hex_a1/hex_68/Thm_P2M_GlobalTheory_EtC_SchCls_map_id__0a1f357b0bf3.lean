-- Prove2me | Theorems.hex_a1.hex_68.Thm_P2M_GlobalTheory_EtC_SchCls_map_id__0a1f357b0bf3
-- name    : P2M_GlobalTheory_EtC_SchCls_map_id__0a1f357b0bf3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:17:03.082162+00:00
-- url     : https://prove2.me/theorems/a16806d2-e7c7-51f9-b7a9-5d74114cea77
-- title:
--   P2 M Global Theory Et C Sch Cls map id  0a1f357b0bf3: P2 M Global Theory Et C Sch Cls map id  0a1f357b0bf3
-- statement:
--   The P2 M Global Theory Et C Sch Cls map id  0a1f357b0bf3 construction uses the P2 M Global Theory Et C Sch Cls map id  0a1f357b0bf3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchClsCocycleSec.lean#L32-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchClsCocycleSec.lean#L32-L32

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_64.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchClsCocycleSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.SchCls
variable {R : Type} [CommRing R]

theorem P2M_GlobalTheory_EtC_SchCls_map_id__0a1f357b0bf3 {F : Shv R} {U : Scheme.{0}} (y : Sec F U) : Sec.map (𝟙 F) y = y := by sorry

alias «GlobalTheory».«EtC».«SchCls».«map_id'» := P2M_GlobalTheory_EtC_SchCls_map_id__0a1f357b0bf3
