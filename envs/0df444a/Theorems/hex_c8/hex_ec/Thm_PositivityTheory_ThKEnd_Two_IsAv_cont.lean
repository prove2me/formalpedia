-- Prove2me | Theorems.hex_c8.hex_ec.Thm_PositivityTheory_ThKEnd_Two_IsAv_cont
-- name    : PositivityTheory.ThKEnd.Two.IsAv.cont
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:22:34.138145+00:00
-- url     : https://prove2.me/theorems/c8ec7aea-8f1a-5248-8616-5745950d60b1
-- title:
--   Is Av: cont
-- statement:
--   The Is Av construction uses the cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/RightOfFd.lean#L140-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/RightOfFd.lean#L140-L149

import Mathlib
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G}
variable [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
variable {H : Type} [Group H] {ι : G →* H} {f c c' : H → ℂ}

theorem PositivityTheory.ThKEnd.Two.IsAv.cont [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [FirstCountableTopology H] (L : Lat Γ)
    (h : IsAv Γ ι f c) (hι : Continuous ι) (hc : Continuous f) (hf : ∀ γ ∈ Γ, ∀ x, f (ι γ * x) = f x) : Continuous c := by sorry
