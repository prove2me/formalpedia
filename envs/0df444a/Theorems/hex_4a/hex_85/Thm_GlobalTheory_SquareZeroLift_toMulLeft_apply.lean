-- Prove2me | Theorems.hex_4a.hex_85.Thm_GlobalTheory_SquareZeroLift_toMulLeft_apply
-- name    : GlobalTheory.SquareZeroLift.toMulLeft_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:52:20.788982+00:00
-- url     : https://prove2.me/theorems/4a859cf3-cff7-589b-85c8-79840a078417
-- title:
--   Square Zero Lift: to Mul Left apply
-- statement:
--   The Square Zero Lift construction uses the to Mul Left apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgHomLiftSquareZeroOfFormallyEtaleAwayDepth.lean#L202-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgHomLiftSquareZeroOfFormallyEtaleAwayDepth.lean#L202-L204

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

theorem GlobalTheory.SquareZeroLift.toMulLeft_apply (g h : R) (s : S) :
    toMulLeft S g h (algebraMap S _ s) = algebraMap S _ s := by sorry
