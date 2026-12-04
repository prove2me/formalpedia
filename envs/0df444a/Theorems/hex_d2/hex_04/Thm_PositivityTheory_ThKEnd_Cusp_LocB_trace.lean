-- Prove2me | Theorems.hex_d2.hex_04.Thm_PositivityTheory_ThKEnd_Cusp_LocB_trace
-- name    : PositivityTheory.ThKEnd.Cusp.LocB.trace
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:06:11.756102+00:00
-- url     : https://prove2.me/theorems/d20444df-9a1a-5227-baaa-05ec033473b4
-- title:
--   Loc B: trace
-- statement:
--   The Loc B construction uses the trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ColOpSingle.lean#L118-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ColOpSingle.lean#L118-L143

import Definitions.hex_31.hex_61.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LeSuccIff
import Definitions.hex_91.hex_64.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ColOpSingle
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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
  {ξ : kˣ →* ℂˣ} {ψ : AddChar k ℂ} {c : ℤ} {l : (Matrix (Fin n) (Fin d) k → ℂ) →ₗ[ℂ] ℂ} {i₀ i₁ : Fin d}

theorem PositivityTheory.ThKEnd.Cusp.LocB.trace (h : IsUnif ϖ) (hi : i₀ ≠ i₁) (a : Fin n) (p : ℤ) (β γ γ' : Fin d → ℤ) (h1 : ∀ y, y ≠ i₁ → γ' y = γ y)
    (h2 : γ' i₁ ≤ β i₁ + 1) (Y : Matrix (Fin n) (Fin d) k) (hY : ¬ LinearIndependent k ![fun a => Y a i₀, fun a => Y a i₁])
    (hm : Y ∈ Piv ϖ a i₀ (ex a i₀ p ∅ β γ)) : Y ∈ Piv ϖ a i₀ (ex a i₀ p ∅ β γ') := by sorry
