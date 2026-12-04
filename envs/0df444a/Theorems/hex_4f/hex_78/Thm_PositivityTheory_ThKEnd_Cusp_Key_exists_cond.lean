-- Prove2me | Theorems.hex_4f.hex_78.Thm_PositivityTheory_ThKEnd_Cusp_Key_exists_cond
-- name    : PositivityTheory.ThKEnd.Cusp.Key.exists_cond
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:01:39.922166+00:00
-- url     : https://prove2.me/theorems/4f78dcb5-ae68-551b-a8eb-5a302e2b5f67
-- title:
--   Key: exists cond
-- statement:
--   The Key construction uses the exists cond property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ExistsCond.lean#L57-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ExistsCond.lean#L57-L108

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_e0.hex_55.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ExistsCond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp PositivityTheory.ThKEnd.Cusp.Key
open scoped Matrix
open Filter Topology ValuativeRel GlobalTheory.SplitFlip GlobalTheory.SplitWeil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ}

theorem PositivityTheory.ThKEnd.Cusp.Key.exists_cond {ϖ : kˣ} (hϖ : IsUnif ϖ) {ψ : AddChar k ℂ} (hc : Continuous ψ) (h1 : ψ ≠ 1) : ∃ c : ℤ,
    (∀ x, valuation k x ≤ valuation k ((ϖ ^ c : kˣ) : k) → ψ x = 1) ∧
      ∃ x, valuation k x ≤ valuation k ((ϖ ^ (c - 1) : kˣ) : k) ∧ ψ x ≠ 1 := by sorry
