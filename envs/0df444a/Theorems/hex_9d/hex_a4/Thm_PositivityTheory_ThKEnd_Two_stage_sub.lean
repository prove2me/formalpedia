-- Prove2me | Theorems.hex_9d.hex_a4.Thm_PositivityTheory_ThKEnd_Two_stage_sub
-- name    : PositivityTheory.ThKEnd.Two.stage_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:38:05.604244+00:00
-- url     : https://prove2.me/theorems/9da4d548-9887-55ea-8cf8-f3127ed2b61a
-- title:
--   Two: stage sub
-- statement:
--   The Two construction uses the stage sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/StageSub.lean#L28-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/StageSub.lean#L28-L43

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
variable [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [MeasurableSpace B] [BorelSpace B]
  [LocallyCompactSpace B] [SecondCountableTopology B] [T2Space B] {ΓB : Subgroup B}

theorem PositivityTheory.ThKEnd.Two.stage_sub [Countable Γ] [DiscreteTopology Γ] (hS : IsClosed (S : Set G)) (hA : IsClosed (A : Set G)) (hAS : A ≤ S)
    {ι : B →* G} (cι : Continuous ι) (hι : ∀ b, ι b ∈ S) {π : S →* B} (cπ : Continuous π) (πι : ∀ b, π ⟨ι b, hι b⟩ = b)
    (ker : ∀ s : S, π s = 1 ↔ s.1 ∈ A) (hB : ∀ b ∈ ΓB, ι b ∈ Γ) (hπ : ∀ s : S, s.1 ∈ Γ → π s ∈ ΓB)
    (LA : Lat (Γ.subgroupOf A)) (LB : Lat ΓB) : Lat (Γ.subgroupOf S) ∧ ∀ f cA c : G → ℂ, Continuous f →
      (∀ γ ∈ Γ, ∀ x, f (γ * x) = f x) → IsAv (Γ.subgroupOf A) Subtype.val f cA → IsAv ΓB ι cA c →
      IsAv (Γ.subgroupOf S) Subtype.val f c := by sorry
