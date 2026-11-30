-- Prove2me | Theorems.hex_95.hex_e5.Thm_GlobalTheory_BranchBound_branching_D1_le_weight_difference
-- name    : GlobalTheory.BranchBound.branching_D1_le_weight_difference
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:33:55.386129+00:00
-- url     : https://prove2.me/theorems/95e5c5c1-49c1-5a09-8d1d-792aefe58986
-- title:
--   Branch Bound: branching D1 le weight difference
-- statement:
--   The Branch Bound construction uses the branching D1 le weight difference property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogBranchingConstantSqLe.lean#L9-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogBranchingConstantSqLe.lean#L9-L25

import Mathlib
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_28.hex_e5.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_FiniteDimensionalNablaSq
import Definitions.hex_d9.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBranchingConstantSqLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
open GlobalTheory GlobalTheory.BranchBound

theorem GlobalTheory.BranchBound.branching_D1_le_weight_difference (n : ℕ) (lam : DomWeight (n + 1)) (sg : DomWeight n) :
    Formalism.MainNotions.PrimeDegreeVariant.D1 rfl lam sg ≤ lam.w 0 - lam.w (Fin.last n) := by sorry
