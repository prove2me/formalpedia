-- Prove2me | Theorems.hex_8a.hex_43.Thm_PositivityTheory_ThKEnd_Comp_SoL_sum_N
-- name    : PositivityTheory.ThKEnd.Comp.SoL.sum_N
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:35:21.345365+00:00
-- url     : https://prove2.me/theorems/8a43a414-bc26-5ccc-ba6e-2176946af898
-- title:
--   So L: sum N
-- statement:
--   The So L construction uses the sum N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/EigenKillSet.lean#L245-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/EigenKillSet.lean#L245-L258

import Definitions.hex_71.hex_df.Def_Development_WeilBound_ThetaLifts_SmallCones_SoDefs
import Definitions.hex_58.hex_7f.Def_Development_WeilBound_ThetaLifts_SmallCones_ExpAlg
import Definitions.hex_9c.hex_64.Def_Development_WeilBound_ThetaLifts_SmallCones_FourierUniq
import Definitions.hex_8f.hex_9f.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_SoStatement
import Definitions.hex_3b.hex_ac.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDict
import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
import Definitions.hex_3d.hex_69.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_ConeIntegralFactorisation
import Definitions.hex_08.hex_45.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_EigenKillSet
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv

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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Comp PositivityTheory.ThKEnd.Comp.SoL
open GlobalTheory.WeilM GlobalTheory.SplitFlip Matrix ValuativeRel Topology PositivityTheory.KCo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d d₁ : ℕ}
variable {S : Finset (Fin n)} {i : Fin n}

theorem PositivityTheory.ThKEnd.Comp.SoL.sum_N (hi : i ∉ S) {ν α : kˣ →* ℂˣ} {N : Submodule ℂ (Matrix (Fin n) (Fin d) k → ℂ)}
    (hN : ∀ g, ∀ Φ, Sup S Φ → omB ν α g 1 Φ - Φ ∈ N) {Q : Type} [Fintype Q] (a : Q → S → k)
    {Φ : Matrix (Fin n) (Fin d) k → ℂ} (hΦ : Sup S Φ) :
    Sup S (fun Y => ∑ q, Φ (mv S i 1 (a q) Y)) ∧ (fun Y => ∑ q, Φ (mv S i 1 (a q) Y)) - (Fintype.card Q : ℂ) • Φ ∈ N := by sorry
