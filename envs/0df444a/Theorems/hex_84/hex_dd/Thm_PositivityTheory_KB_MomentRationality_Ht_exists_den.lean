-- Prove2me | Theorems.hex_84.hex_dd.Thm_PositivityTheory_KB_MomentRationality_Ht_exists_den
-- name    : PositivityTheory.KB.MomentRationality.Ht.exists_den
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:23:37.648554+00:00
-- url     : https://prove2.me/theorems/84dd4c11-ff9f-4399-8694-a7dcf47025e1
-- title:
--   Ht: exists den
-- statement:
--   The Ht construction uses the exists den property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/OneLeAbsNorm.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/OneLeAbsNorm.lean#L9-L13

import Mathlib
import Definitions.hex_d7.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_OneLeAbsNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Ht
variable {L : Type*} [Field L] [NumberField L]

theorem PositivityTheory.KB.MomentRationality.Ht.exists_den (s : Finset L) : ∃ d : ℤ, d ≠ 0 ∧ ∀ x ∈ s, IsIntegral ℤ ((d : L) * x) := by sorry
