-- Prove2me | Theorems.hex_c0.hex_05.Thm_GlobalTheory_AdmClasses_ClosedClass_push
-- name    : GlobalTheory.AdmClasses.ClosedClass.push
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:09:56.041429+00:00
-- url     : https://prove2.me/theorems/c00549b3-5387-599c-a1fd-1982505a1183
-- title:
--   Closed Class: push
-- statement:
--   The Closed Class construction uses the push property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleClassesPropsOfFlatCoefficient.lean#L53-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleClassesPropsOfFlatCoefficient.lean#L53-L66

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
variable [TopologicalSpace G]
variable {M M' : Type} [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M']
  {π : Representation O G M} {π' : Representation O G M'}

theorem GlobalTheory.AdmClasses.ClosedClass.push (h : ClosedClass Ad) {c c' : O} (hcc : c' ∣ c) (hc : ∀ m : M, c • m = 0)
    (hc' : ∀ m : M', c' • m = 0) (f : M →ₗ[O] M') (hf : ∀ σ x, f (π σ x) = π' σ (f x))
    (z : ↥(Z1 π ⊤)) (z' : ↥(Z1 π' ⊤)) (hz : ∀ g, (z' : G → M') g = f ((z : G → M) g))
    (h1 : Ad _ (extRep π hc z)) (h2 : Ad _ π') : Ad _ (extRep π' hc' z') := by sorry
