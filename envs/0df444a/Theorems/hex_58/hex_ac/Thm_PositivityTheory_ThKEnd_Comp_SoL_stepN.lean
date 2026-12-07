-- Prove2me | Theorems.hex_58.hex_ac.Thm_PositivityTheory_ThKEnd_Comp_SoL_stepN
-- name    : PositivityTheory.ThKEnd.Comp.SoL.stepN
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:35:41.254072+00:00
-- url     : https://prove2.me/theorems/58acb4ea-4b4f-55b1-bb1f-912b20cae0a2
-- title:
--   So L: step N
-- statement:
--   The So L construction uses the step N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/EigenKillSet.lean#L260-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/EigenKillSet.lean#L260-L340

import Definitions.hex_71.hex_df.Def_Development_WeilBound_ThetaLifts_SmallCones_SoDefs
import Definitions.hex_58.hex_7f.Def_Development_WeilBound_ThetaLifts_SmallCones_ExpAlg
import Definitions.hex_9c.hex_64.Def_Development_WeilBound_ThetaLifts_SmallCones_FourierUniq
import Definitions.hex_8f.hex_9f.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_SoStatement
import Definitions.hex_3b.hex_ac.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDict
import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
import Definitions.hex_3d.hex_69.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_ConeIntegralFactorisation
import Definitions.hex_08.hex_45.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_EigenKillSet
import Theorems.hex_7c.hex_3f.Thm_Formalism_L2_Col_WmSchw_insert
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem PositivityTheory.ThKEnd.Comp.SoL.stepN (hi : i ∉ S) {ν α : kˣ →* ℂˣ} (hν : USm ν) (h1 : ν ≠ 1) {N : Submodule ℂ (Matrix (Fin n) (Fin d) k → ℂ)}
    (hN : ∀ g, ∀ Φ, Sup S Φ → omB ν α g 1 Φ - Φ ∈ N) {Φ : Matrix (Fin n) (Fin d) k → ℂ}
    (hΦ : Φ ∈ SB (Matrix (Fin n) (Fin d) k)) (h0 : ∀ Y : Matrix (Fin n) (Fin d) k, ¬ LinearIndepOn k Y S → Φ Y = 0) :
    ∃ Ψ ∈ SB (Matrix (Fin n) (Fin d) k), (∀ Y : Matrix (Fin n) (Fin d) k, ¬ LinearIndepOn k Y (insert i S : Finset _) → Ψ Y = 0) ∧ Φ - Ψ ∈ N := by sorry
