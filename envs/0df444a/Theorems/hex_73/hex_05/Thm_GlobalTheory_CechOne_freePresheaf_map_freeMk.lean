-- Prove2me | Theorems.hex_73.hex_05.Thm_GlobalTheory_CechOne_freePresheaf_map_freeMk
-- name    : GlobalTheory.CechOne.freePresheaf_map_freeMk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T14:54:53.217809+00:00
-- url     : https://prove2.me/theorems/73052f9b-b547-51d7-83ba-756de7c7402b
-- title:
--   Cech One: free Presheaf map free Mk
-- statement:
--   The Cech One construction uses the free Presheaf map free Mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingSumThreeTerms.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingSumThreeTerms.lean#L54-L56

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_f9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingSumThreeTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CechOne
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]

theorem GlobalTheory.CechOne.freePresheaf_map_freeMk (R : Type) [CommRing R] {P Q : PSh} (α : P ⟶ Q) (U : Scheme.{0}) (x : P.obj (op U)) :
    (((freeP R).map α).app (op U)).hom (ModuleCat.freeMk (ULift.up x)) = ModuleCat.freeMk (ULift.up (α.app (op U) x)) := by sorry
