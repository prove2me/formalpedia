-- Prove2me | Theorems.hex_b0.hex_39.Thm_GlobalTheory_EtC_GmStep_laurentMap_isIntegral
-- name    : GlobalTheory.EtC.GmStep.laurentMap_isIntegral
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:54:03.824542+00:00
-- url     : https://prove2.me/theorems/b039e810-659c-5c1b-a6ae-688815c024d9
-- title:
--   Gm Step: laurent Map is Integral
-- statement:
--   The Gm Step construction uses the laurent Map is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentMapIsIntegral.lean#L112-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentMapIsIntegral.lean#L112-L126

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.GmStep
variable (R : Type) [CommRing R]
variable {R}
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial
variable (R : Type) [CommRing R]
variable {R}

theorem GlobalTheory.EtC.GmStep.laurentMap_isIntegral {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : f.IsIntegral) : (_root_.GlobalTheory.EtC.GmStep.laurentMap f).IsIntegral := by sorry
