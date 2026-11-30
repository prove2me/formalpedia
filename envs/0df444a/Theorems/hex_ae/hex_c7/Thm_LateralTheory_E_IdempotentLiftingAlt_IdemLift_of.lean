-- Prove2me | Theorems.hex_ae.hex_c7.Thm_LateralTheory_E_IdempotentLiftingAlt_IdemLift_of
-- name    : LateralTheory.E.IdempotentLiftingAlt.IdemLift_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:03:10.90833+00:00
-- url     : https://prove2.me/theorems/aec725fe-bb8b-5a4f-9a74-e449170083ee
-- title:
--   Idempotent Lifting Alt: Idem Lift of
-- statement:
--   The Idempotent Lifting Alt construction uses the Idem Lift of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LZIdemSumApprox.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LZIdemSumApprox.lean#L35-L37

import Definitions.hex_89.hex_4c.Def_Development_EtaleCohomology_EtaleSheaves_StandardChartsLineZero
import Definitions.hex_23.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_LZIdemSumApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.StandardEtaleChartsIdempotentGluing
open LateralTheory LateralTheory.E LateralTheory.E.IdempotentLiftingAlt
variable {A K : Type} [CommRing A] [IsLocalRing A] [Field K] [Algebra A K]

theorem LateralTheory.E.IdempotentLiftingAlt.IdemLift_of (hN : LZIdemSumNoeth) (hA : LZIdemSumApprox) : LateralTheory.E.StandardEtaleChartsIdempotentGluing.IdemLift := by sorry
