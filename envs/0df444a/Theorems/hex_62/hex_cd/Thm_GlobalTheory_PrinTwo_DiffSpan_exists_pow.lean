-- Prove2me | Theorems.hex_62.hex_cd.Thm_GlobalTheory_PrinTwo_DiffSpan_exists_pow
-- name    : GlobalTheory.PrinTwo.DiffSpan.exists_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:55:50.733187+00:00
-- url     : https://prove2.me/theorems/62cd7e14-a609-4b3d-9571-a4751473cb2d
-- title:
--   Diff Span: exists pow
-- statement:
--   The Diff Span construction uses the exists pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferenceSpanLeStableSubspace.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferenceSpanLeStableSubspace.lean#L28-L36

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_43.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BallIndicatorSmallerBallsSumStatement
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferenceSpanLeStableSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.DiffSpan
open GlobalTheory.PrinTwo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.PrinTwo.DiffSpan.exists_pow (t : kˣ) (ht : 1 < valuation k (t : k)) (z : k) (s : kˣ) :
    ∃ n : ℕ, valuation k z ≤ valuation k (((t ^ n * s : kˣ)) : k) := by sorry
