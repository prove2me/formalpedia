-- Prove2me | Theorems.hex_a8.hex_5c.Thm_P2M_GlobalTheory_EtC_Stair_map_add__ba2a11e57811
-- name    : P2M_GlobalTheory_EtC_Stair_map_add__ba2a11e57811
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:23:42.758802+00:00
-- url     : https://prove2.me/theorems/a85c9b8f-e0cb-5684-8703-7b8ad3304316
-- title:
--   P2 M Global Theory Et C Stair map add  ba2a11e57811: P2 M Global Theory Et C Stair map add  ba2a11e57811
-- statement:
--   The P2 M Global Theory Et C Stair map add  ba2a11e57811 construction uses the P2 M Global Theory Et C Stair map add  ba2a11e57811 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleComplexStaircaseLocallyExact.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleComplexStaircaseLocallyExact.lean#L24-L25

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

theorem P2M_GlobalTheory_EtC_Stair_map_add__ba2a11e57811 {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} (s t : Sec F U) :
    Sec.map φ (s + t) = Sec.map φ s + Sec.map φ t := by sorry

alias «GlobalTheory».«EtC».«Stair».«map_add'» := P2M_GlobalTheory_EtC_Stair_map_add__ba2a11e57811
