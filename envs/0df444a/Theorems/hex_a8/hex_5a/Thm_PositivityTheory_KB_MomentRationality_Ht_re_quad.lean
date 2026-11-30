-- Prove2me | Theorems.hex_a8.hex_5a.Thm_PositivityTheory_KB_MomentRationality_Ht_re_quad
-- name    : PositivityTheory.KB.MomentRationality.Ht.re_quad
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:28:09.56401+00:00
-- url     : https://prove2.me/theorems/a85a489b-eba5-430a-aa37-95bfd2aea6db
-- title:
--   Ht: re quad
-- statement:
--   The Ht construction uses the re quad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/SubLeSumAbsConsecutiveDiff.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/SubLeSumAbsConsecutiveDiff.lean#L17-L19

import Mathlib
import Definitions.hex_33.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_SubLeSumAbsConsecutiveDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Ht
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem PositivityTheory.KB.MomentRationality.Ht.re_quad (A : Matrix n n ℂ) (v : n → ℂ) :
    (star v ⬝ᵥ ((Aᴴ * A) *ᵥ v)).re = ∑ i, ‖(A *ᵥ v) i‖ ^ 2 := by sorry
