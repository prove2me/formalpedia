-- Prove2me | Theorems.hex_9e.hex_97.Thm_GlobalTheory_AlmostEt_exists_lagrange_resolvent
-- name    : GlobalTheory.AlmostEt.exists_lagrange_resolvent
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:29:52.587252+00:00
-- url     : https://prove2.me/theorems/9e972d98-f70a-57d9-bf85-066efb48928e
-- title:
--   Almost Et: exists lagrange resolvent
-- statement:
--   The Almost Et construction uses the exists lagrange resolvent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLagrangeResolventOfPGroupFaithful.lean#L10-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLagrangeResolventOfPGroupFaithful.lean#L10-L66

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_1a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSurjHomZmodOfIsPGroupStatement
import Definitions.hex_9f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLagrangeResolventOfPGroupFaithful
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt

theorem GlobalTheory.AlmostEt.exists_lagrange_resolvent : ∀ (L : Type) [Field L] (p : ℕ), p.Prime → ∀ (G : Type) [Group G]
    [MulSemiringAction G L] [Finite G] [Nontrivial G] [FaithfulSMul G L], IsPGroup p G →
    ∀ ζ : L, IsPrimitiveRoot ζ p → (∀ g : G, g • ζ = ζ) →
    ∃ (σ : G) (α : L), α ≠ 0 ∧ σ • α = ζ * α ∧ ∀ g : G, g • α ^ p = α ^ p := by sorry
