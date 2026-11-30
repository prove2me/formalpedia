-- Prove2me | Theorems.hex_9a.hex_cb.Thm_GlobalTheory_ReducedNormExists_isUnit_one_tmul_iff
-- name    : GlobalTheory.ReducedNormExists.isUnit_one_tmul_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:10:10.582917+00:00
-- url     : https://prove2.me/theorems/9acb48ce-715a-4927-baac-72de54587706
-- title:
--   Reduced Norm Exists: is Unit one tmul iff
-- statement:
--   The Reduced Norm Exists construction uses the is Unit one tmul iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetGenMatIsHomogeneous.lean#L13-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetGenMatIsHomogeneous.lean#L13-L48

import Mathlib
import Definitions.hex_8d.hex_1a.Def_GroundTheory_Brauer_Splitting
import Definitions.hex_5a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetGenMatIsHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.ReducedNormExists
open MvPolynomial TensorProduct

theorem GlobalTheory.ReducedNormExists.isUnit_one_tmul_iff {K E B : Type} [Field K] [Field E] [Algebra K E] [Ring B]
    [Algebra K B] [FiniteDimensional K B] (x : B) :
    IsUnit ((1 : E) ⊗ₜ[K] x) ↔ IsUnit x := by sorry
