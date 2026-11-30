-- Prove2me | Theorems.hex_49.hex_80.Thm_PositivityTheory_ThKEnd_Two_cnt_sub
-- name    : PositivityTheory.ThKEnd.Two.cnt_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:25:51.29632+00:00
-- url     : https://prove2.me/theorems/4980e759-638d-52e2-b060-321feccc2d99
-- title:
--   Two: cnt sub
-- statement:
--   The Two construction uses the cnt sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/StageSub.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/StageSub.lean#L15-L18

import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
import Definitions.hex_50.hex_5b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjugateSubgroup
import Definitions.hex_e0.hex_de.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_StageSub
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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open MeasureTheory
variable {G B : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] {Γ S A : Subgroup G}

theorem PositivityTheory.ThKEnd.Two.cnt_sub [Countable Γ] [DiscreteTopology Γ] (S : Subgroup G) : Countable (Γ.subgroupOf S) ∧ DiscreteTopology (Γ.subgroupOf S) := by sorry
