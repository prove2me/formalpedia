-- Prove2me | Theorems.hex_88.hex_1c.Thm_PositivityTheory_ThKG_Loc_Bump_cont_bet
-- name    : PositivityTheory.ThKG.Loc.Bump.cont_bet
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T14:00:29.061702+00:00
-- url     : https://prove2.me/theorems/881c0999-abb7-5bb4-bcae-58c0c75f8822
-- title:
--   Bump: cont bet
-- statement:
--   The Bump construction uses the cont bet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/RationalWeightSuccMulInvNorm.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/RationalWeightSuccMulInvNorm.lean#L24-L24

import Definitions.hex_11.hex_33.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_ContinuousOnRationalWeight
import Definitions.hex_e5.hex_5b.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_RationalWeightSuccMulInvNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Bump
open MeasureTheory Filter Topology Set
open scoped SchwartzMap RealInnerProductSpace ComplexConjugate
variable {ι : Type} [Fintype ι] {n : Type} [Fintype n] {K : Type} [TopologicalSpace K]

theorem PositivityTheory.ThKG.Loc.Bump.cont_bet {ξ : K → ι → n → ℂ} (h : Continuous ξ) : Continuous (bet ξ) := by sorry
