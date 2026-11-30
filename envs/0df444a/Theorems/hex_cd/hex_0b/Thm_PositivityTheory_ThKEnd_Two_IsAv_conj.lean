-- Prove2me | Theorems.hex_cd.hex_0b.Thm_PositivityTheory_ThKEnd_Two_IsAv_conj
-- name    : PositivityTheory.ThKEnd.Two.IsAv.conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:27:31.4483+00:00
-- url     : https://prove2.me/theorems/cd0b92ca-ec3b-5f03-a15c-de865c0c17c7
-- title:
--   Is Av: conj
-- statement:
--   The Is Av construction uses the conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/RightOfFd.lean#L107-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/RightOfFd.lean#L107-L129

import Mathlib
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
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

theorem PositivityTheory.ThKEnd.Two.IsAv.conj (L : Lat Γ) (h : IsAv Γ ι f c) (e : G ≃ₜ* G) (he : ∀ x, e x ∈ Γ ↔ x ∈ Γ) {γ : H}
    (hγ : ∀ u, ι u * γ = γ * ι (e u)) (hf : ∀ x, f (γ * x) = f x) (x : H) : c (γ * x) = c x := by sorry
