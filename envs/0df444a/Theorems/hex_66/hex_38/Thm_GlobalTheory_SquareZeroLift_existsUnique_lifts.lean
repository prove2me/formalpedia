-- Prove2me | Theorems.hex_66.hex_38.Thm_GlobalTheory_SquareZeroLift_existsUnique_lifts
-- name    : GlobalTheory.SquareZeroLift.existsUnique_lifts
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:03:35.908283+00:00
-- url     : https://prove2.me/theorems/6638cf29-cd11-4211-815d-b202c54ef020
-- title:
--   Square Zero Lift: exists Unique lifts
-- statement:
--   The Square Zero Lift construction uses the exists Unique lifts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgHomLiftSquareZeroOfFormallyEtaleAwayDepth.lean#L118-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgHomLiftSquareZeroOfFormallyEtaleAwayDepth.lean#L118-L146

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_4d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomLiftSquareZeroOfFormallyEtaleAwayDepth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.SquareZeroLift
open RingTheory.Sequence
open scoped Pointwise
variable {R : Type} [CommRing R] {A : Type} [CommRing A] [Algebra R A]
  {S T : Type} [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
  (π : S →ₐ[R] T) (φ : A →ₐ[R] T)

theorem GlobalTheory.SquareZeroLift.existsUnique_lifts (hπ : Function.Surjective π) (hI : RingHom.ker π ^ 2 = ⊥) (g : R)
    (hA : Algebra.FormallyEtale (Localization.Away g) (TensorProduct R (Localization.Away g) A))
    {C : Type} [CommRing C] [Algebra R C] (σ : S →ₐ[R] C) (hg : IsUnit (algebraMap R C g)) :
    ∃! α : A →ₐ[R] C, Lifts π φ σ α := by sorry
