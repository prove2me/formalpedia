-- Prove2me | Theorems.hex_c0.hex_10.Thm_PositivityTheory_KB_MomentRationality_Ht_sum_norm_unitary
-- name    : PositivityTheory.KB.MomentRationality.Ht.sum_norm_unitary
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:23:52.01418+00:00
-- url     : https://prove2.me/theorems/c0101e0f-a12f-42d0-a6b8-50dbdd433615
-- title:
--   Ht: sum norm unitary
-- statement:
--   The Ht construction uses the sum norm unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/SubLeSumAbsConsecutiveDiff.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/SubLeSumAbsConsecutiveDiff.lean#L21-L27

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

theorem PositivityTheory.KB.MomentRationality.Ht.sum_norm_unitary {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (u : n → ℂ) :
    ∑ i, ‖(U *ᵥ u) i‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 := by sorry
