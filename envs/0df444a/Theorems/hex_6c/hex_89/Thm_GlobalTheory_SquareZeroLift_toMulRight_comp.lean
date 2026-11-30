-- Prove2me | Theorems.hex_6c.hex_89.Thm_GlobalTheory_SquareZeroLift_toMulRight_comp
-- name    : GlobalTheory.SquareZeroLift.toMulRight_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:03:19.933056+00:00
-- url     : https://prove2.me/theorems/6c899c1b-aa53-410f-8dcb-5e28918133a5
-- title:
--   Square Zero Lift: to Mul Right comp
-- statement:
--   The Square Zero Lift construction uses the to Mul Right comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgHomLiftSquareZeroOfFormallyEtaleAwayDepth.lean#L213-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgHomLiftSquareZeroOfFormallyEtaleAwayDepth.lean#L213-L214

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

theorem GlobalTheory.SquareZeroLift.toMulRight_comp (g h : R) : (toMulRight S g h).comp (toAway S h) = toAway S (g * h) := by sorry
