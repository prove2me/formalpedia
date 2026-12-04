-- Prove2me | Theorems.hex_67.hex_31.Thm_PositivityTheory_ThKEnd_Cusp_LocB_le_succ_iff
-- name    : PositivityTheory.ThKEnd.Cusp.LocB.le_succ_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:05:35.096754+00:00
-- url     : https://prove2.me/theorems/67310e58-146a-5eb2-81dd-d19d84a67e56
-- title:
--   Loc B: le succ iff
-- statement:
--   The Loc B construction uses the le succ iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/LeSuccIff.lean#L46-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/LeSuccIff.lean#L46-L53

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_31.hex_61.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LeSuccIff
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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp PositivityTheory.ThKEnd.Cusp.LocB
open ValuativeRel GlobalTheory.WeilM GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ} {ϖ : kˣ}

theorem PositivityTheory.ThKEnd.Cusp.LocB.le_succ_iff (h : IsUnif ϖ) {e : ℤ} {x : k} : Le ϖ (e + 1) x ↔ Le ϖ e x ∧ valuation k x ≠ valuation k (ϖ : k) ^ e := by sorry
