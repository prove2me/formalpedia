-- Prove2me | Theorems.hex_4c.hex_06.Thm_GlobalTheory_SquareZeroLift_toAway_apply
-- name    : GlobalTheory.SquareZeroLift.toAway_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:03:50.871833+00:00
-- url     : https://prove2.me/theorems/4c06e2a7-c922-4036-ba56-a0497ca1b27d
-- title:
--   Square Zero Lift: to Away apply
-- statement:
--   The Square Zero Lift construction uses the to Away apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgHomLiftSquareZeroOfFormallyEtaleAwayDepth.lean#L160-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgHomLiftSquareZeroOfFormallyEtaleAwayDepth.lean#L160-L160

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

theorem GlobalTheory.SquareZeroLift.toAway_apply (g : R) (s : S) : toAway S g s = algebraMap S _ s := by sorry
