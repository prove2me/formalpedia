-- Prove2me | Theorems.hex_6b.hex_94.Thm_GlobalTheory_CechOne_freePresheaf_obj_map_freeMk
-- name    : GlobalTheory.CechOne.freePresheaf_obj_map_freeMk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T14:54:39.992156+00:00
-- url     : https://prove2.me/theorems/6b941565-4f81-586f-89f6-bcd830501752
-- title:
--   Cech One: free Presheaf obj map free Mk
-- statement:
--   The Cech One construction uses the free Presheaf obj map free Mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingSumThreeTerms.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingSumThreeTerms.lean#L58-L60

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

theorem GlobalTheory.CechOne.freePresheaf_obj_map_freeMk (R : Type) [CommRing R] (P : PSh) {U V : Scheme.{0}} (g : V ⟶ U) (x : P.obj (op U)) :
    (((freeP R).obj P).map g.op).hom (ModuleCat.freeMk (ULift.up x)) = ModuleCat.freeMk (ULift.up (P.map g.op x)) := by sorry
