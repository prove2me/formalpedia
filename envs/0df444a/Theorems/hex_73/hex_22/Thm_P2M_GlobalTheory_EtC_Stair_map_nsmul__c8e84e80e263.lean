-- Prove2me | Theorems.hex_73.hex_22.Thm_P2M_GlobalTheory_EtC_Stair_map_nsmul__c8e84e80e263
-- name    : P2M_GlobalTheory_EtC_Stair_map_nsmul__c8e84e80e263
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:23:46.269708+00:00
-- url     : https://prove2.me/theorems/73228a7d-b829-5af3-87dc-621a676ff09d
-- title:
--   P2 M Global Theory Et C Stair map nsmul  c8e84e80e263: P2 M Global Theory Et C Stair map nsmul  c8e84e80e263
-- statement:
--   The P2 M Global Theory Et C Stair map nsmul  c8e84e80e263 construction uses the P2 M Global Theory Et C Stair map nsmul  c8e84e80e263 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleComplexStaircaseLocallyExact.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleComplexStaircaseLocallyExact.lean#L18-L19

import Mathlib
import Definitions.hex_90.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendScalarsUliftHomAdditive
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_54.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleComplexStaircaseLocallyExact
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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Stair

theorem P2M_GlobalTheory_EtC_Stair_map_nsmul__c8e84e80e263 {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} (n : ℕ) (s : Sec F U) :
    Sec.map φ (n • s) = n • Sec.map φ s := by sorry

alias «GlobalTheory».«EtC».«Stair».«map_nsmul'» := P2M_GlobalTheory_EtC_Stair_map_nsmul__c8e84e80e263
