-- Prove2me | Theorems.hex_b8.hex_52.Thm_GlobalTheory_SquareZeroLift_toMulRight_apply
-- name    : GlobalTheory.SquareZeroLift.toMulRight_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:52:19.109805+00:00
-- url     : https://prove2.me/theorems/b8523410-fe6d-5b50-88ff-95c3760c344b
-- title:
--   Square Zero Lift: to Mul Right apply
-- statement:
--   The Square Zero Lift construction uses the to Mul Right apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgHomLiftSquareZeroOfFormallyEtaleAwayDepth.lean#L206-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgHomLiftSquareZeroOfFormallyEtaleAwayDepth.lean#L206-L208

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
variable {R : Type} [CommRing R] (S : Type) [CommRing S] [Algebra R S]

theorem GlobalTheory.SquareZeroLift.toMulRight_apply (g h : R) (s : S) :
    toMulRight S g h (algebraMap S _ s) = algebraMap S _ s := by sorry
