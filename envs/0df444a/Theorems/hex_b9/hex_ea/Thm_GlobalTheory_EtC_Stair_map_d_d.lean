-- Prove2me | Theorems.hex_b9.hex_ea.Thm_GlobalTheory_EtC_Stair_map_d_d
-- name    : GlobalTheory.EtC.Stair.map_d_d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:23:42.636693+00:00
-- url     : https://prove2.me/theorems/b9ea61cb-60ff-523d-bc86-94d2bbc8c28a
-- title:
--   Stair: map d d
-- statement:
--   The Stair construction uses the map d d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleComplexStaircaseLocallyExact.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleComplexStaircaseLocallyExact.lean#L33-L36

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

theorem GlobalTheory.EtC.Stair.map_d_d {R : Type} [CommRing R] (K : Cx R) (h i j : ℤ) {U : Scheme.{0}} (w : Sec (K.X h) U) :
    Sec.map (K.d i j) (Sec.map (K.d h i) w) = 0 := by sorry
