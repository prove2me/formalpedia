-- Prove2me | Theorems.hex_59.hex_d1.Thm_GlobalTheory_AdmClasses_ClosedClass_twist
-- name    : GlobalTheory.AdmClasses.ClosedClass.twist
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:10:33.990579+00:00
-- url     : https://prove2.me/theorems/59d15cc1-a175-593c-a461-f50447bfdbc6
-- title:
--   Closed Class: twist
-- statement:
--   The Closed Class construction uses the twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleClassesPropsOfFlatCoefficient.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleClassesPropsOfFlatCoefficient.lean#L36-L41

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmClasses
open GlobalTheory.AdmLoc TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1)
variable {O G : Type} [CommRing O] [Group G]
variable {Ad : ∀ (M : Type) [AddCommGroup M] [Module O M], Representation O G M → Prop}

theorem GlobalTheory.AdmClasses.ClosedClass.twist (h : ClosedClass Ad) (χ : G →* Oˣ) :
    ClosedClass (fun M _ _ π => Ad M (twistRep π χ)) := by sorry
