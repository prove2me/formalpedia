-- Prove2me | Theorems.hex_70.hex_e8.Thm_GlobalTheory_PrinTwo_DiffSpan_decomp
-- name    : GlobalTheory.PrinTwo.DiffSpan.decomp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:54:17.725866+00:00
-- url     : https://prove2.me/theorems/70e83411-5e01-5dd8-b2e2-628fe422a11a
-- title:
--   Diff Span: decomp
-- statement:
--   The Diff Span construction uses the decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferenceSpanLeStableSubspace.lean#L95-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferenceSpanLeStableSubspace.lean#L95-L98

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

theorem GlobalTheory.PrinTwo.DiffSpan.decomp (s S : kˣ) (h : valuation k (s : k) ≤ valuation k (S : k)) :
    ∃ T : Finset k, T.Nonempty ∧ (∀ t ∈ T, valuation k t ≤ valuation k (S : k)) ∧
      ∀ c x : k, (ball c S).indicator (1 : k → ℂ) x = ∑ t ∈ T, (ball (c + t) s).indicator 1 x := by sorry
