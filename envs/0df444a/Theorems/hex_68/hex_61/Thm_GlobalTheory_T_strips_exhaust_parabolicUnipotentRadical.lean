-- Prove2me | Theorems.hex_68.hex_61.Thm_GlobalTheory_T_strips_exhaust_parabolicUnipotentRadical
-- name    : GlobalTheory.T.strips_exhaust_parabolicUnipotentRadical
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:37:11.776655+00:00
-- url     : https://prove2.me/theorems/6861d763-651d-5159-85da-35a04c5fc631
-- title:
--   T: strips exhaust parabolic Unipotent Radical
-- statement:
--   The T construction uses the strips exhaust parabolic Unipotent Radical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StripsExhaustParabolicUnipotentRadicalStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StripsExhaustParabolicUnipotentRadicalStatement.lean#L6-L7

import Mathlib
import Definitions.hex_34.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StripsExhaustParabolicUnipotentRadical
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_59.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StripsExhaustParabolicUnipotentRadicalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.strips_exhaust_parabolicUnipotentRadical : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r t : ℕ) (ψ : Fin (r + t) → kˣ →* ℂˣ) (ϖ : k), (∀ i, IsSmoothChar (ψ i)) → ϖ ≠ 0 → valuation k ϖ < 1 → (∀ x : k, valuation k x < 1 → valuation k x ≤ valuation k ϖ) → ∀ y ∈ unipRad k (two (stdSum (rfl : r + t = r + t))), ∃ m, y ∈ strip ψ r ϖ m := by sorry
