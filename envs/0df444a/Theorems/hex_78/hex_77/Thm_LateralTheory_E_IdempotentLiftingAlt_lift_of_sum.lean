-- Prove2me | Theorems.hex_78.hex_77.Thm_LateralTheory_E_IdempotentLiftingAlt_lift_of_sum
-- name    : LateralTheory.E.IdempotentLiftingAlt.lift_of_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:03:28.663985+00:00
-- url     : https://prove2.me/theorems/7877b72e-07cc-5cc4-9d05-b6ea989b0ffa
-- title:
--   Idempotent Lifting Alt: lift of sum
-- statement:
--   The Idempotent Lifting Alt construction uses the lift of sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LZIdemSumApprox.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LZIdemSumApprox.lean#L22-L33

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

theorem LateralTheory.E.IdempotentLiftingAlt.lift_of_sum (B C : Subalgebra A K) (e f : K) (he : e ∈ B) (hf : f ∈ C) (h : e - f ∈ mS B ⊔ mS C) :
    ∃ g ∈ B, g ∈ C ∧ g - e ∈ mS B ∧ g - f ∈ mS C := by sorry
