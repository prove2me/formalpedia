-- Prove2me | Theorems.hex_93.hex_18.Thm_GlobalTheory_SquareZeroLift_localLift
-- name    : GlobalTheory.SquareZeroLift.localLift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:03:29.544677+00:00
-- url     : https://prove2.me/theorems/9318761c-b663-4af9-bd56-990604b617a4
-- title:
--   Square Zero Lift: local Lift
-- statement:
--   The Square Zero Lift construction uses the local Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgHomLiftSquareZeroOfFormallyEtaleAwayDepth.lean#L7-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgHomLiftSquareZeroOfFormallyEtaleAwayDepth.lean#L7-L58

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

theorem GlobalTheory.SquareZeroLift.localLift (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (g : R)
    [Algebra.FormallyEtale (Localization.Away g) (TensorProduct R (Localization.Away g) A)]
    (C : Type) [CommRing C] [Algebra R C] (hg : IsUnit (algebraMap R C g)) (J : Ideal C)
    (hJ : J ^ 2 = ⊥) (f : A →ₐ[R] C ⧸ J) :
    ∃! α : A →ₐ[R] C, (Ideal.Quotient.mkₐ R J).comp α = f := by sorry
