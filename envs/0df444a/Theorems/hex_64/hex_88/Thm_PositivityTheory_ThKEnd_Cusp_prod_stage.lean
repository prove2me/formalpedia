-- Prove2me | Theorems.hex_64.hex_88.Thm_PositivityTheory_ThKEnd_Cusp_prod_stage
-- name    : PositivityTheory.ThKEnd.Cusp.prod_stage
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:25:39.463224+00:00
-- url     : https://prove2.me/theorems/6488856f-a6b3-51be-8a69-dd8dd674ebab
-- title:
--   Cusp: prod stage
-- statement:
--   The Cusp construction uses the prod stage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/StageB.lean#L72-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/StageB.lean#L72-L100

import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
import Definitions.hex_d4.hex_ca.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_StageB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp
open MeasureTheory PositivityTheory.ThKEnd.Two
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] {Γ S A : Subgroup G} {f c : G → ℂ}
variable {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
variable [MeasurableSpace B] [BorelSpace B] [LocallyCompactSpace B] [SecondCountableTopology B] [T2Space B] {Δ : Subgroup B}

theorem PositivityTheory.ThKEnd.Cusp.prod_stage [Countable Γ] [DiscreteTopology Γ] (hA : IsClosed (A : Set G)) (LA : Lat (Γ.subgroupOf A)) (LB : Lat Δ) {ι : B →* G}
    (hι : Continuous ι) (hn : ∀ b, ∀ a ∈ A, ι b * a * (ι b)⁻¹ ∈ A) (π : G → B) (hπ : Continuous π) (hπι : ∀ a ∈ A, ∀ b, π (a * ι b) = b)
    (r1 : ∀ b ∈ Δ, ι b ∈ Γ) (r2 : ∀ γ ∈ Γ, π γ ∈ Δ) : IsClosed (prodG A ι hn : Set G) ∧ Lat (Γ.subgroupOf (prodG A ι hn)) ∧
      ∀ f cA c : G → ℂ, Continuous f → (∀ γ ∈ Γ, ∀ x, f (γ * x) = f x) → IsAv (Γ.subgroupOf A) (fun a => a.1) f cA →
        IsAv Δ ι cA c → IsAv (Γ.subgroupOf (prodG A ι hn)) (fun a => a.1) f c := by sorry
