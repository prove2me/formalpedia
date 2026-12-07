-- Prove2me | Theorems.hex_6e.hex_13.Thm_PositivityTheory_ThKEnd_Comp_SoL_lift
-- name    : PositivityTheory.ThKEnd.Comp.SoL.lift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:32:29.396215+00:00
-- url     : https://prove2.me/theorems/6e13cea0-294b-574c-ac70-2f87f1333c4d
-- title:
--   So L: lift
-- statement:
--   The So L construction uses the lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/EigenKillSet.lean#L426-L514
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/EigenKillSet.lean#L426-L514

import Definitions.hex_71.hex_df.Def_Development_WeilBound_ThetaLifts_SmallCones_SoDefs
import Definitions.hex_58.hex_7f.Def_Development_WeilBound_ThetaLifts_SmallCones_ExpAlg
import Definitions.hex_9c.hex_64.Def_Development_WeilBound_ThetaLifts_SmallCones_FourierUniq
import Definitions.hex_8f.hex_9f.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_SoStatement
import Definitions.hex_3b.hex_ac.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDict
import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
import Definitions.hex_3d.hex_69.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_ConeIntegralFactorisation
import Definitions.hex_08.hex_45.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_EigenKillSet
import Theorems.hex_2b.hex_19.Thm_GlobalTheory_SignedHC_InCoset_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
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

theorem PositivityTheory.ThKEnd.Comp.SoL.lift {A : Type} [AddCommGroup A] [Module ℂ A] {SA : Submodule ℂ A} {ι : A →ₗ[ℂ] (Matrix (Fin n) (Fin d) k → ℂ)}
    {τ : A →ₗ[ℂ] (Matrix (Fin n) (Fin d₁) k → ℂ)} (hb : Set.BijOn ι (SA : Set A) (SB (Matrix (Fin n) (Fin d) k) : Set _))
    {κ : Matrix (Fin d₁) (Fin d) k} {ι' : Matrix (Fin d) (Fin d₁) k} {ρ y' : Fin d → k}
    (e1 : κ * ι' = 1) (e2 : ρ ᵥ* ι' = 0) (e3 : κ *ᵥ y' = 0) (e4 : ρ ⬝ᵥ y' = 1)
    (hkill : ∀ φ ∈ SA, ∀ Y₁, (∀ y, ι φ (Y₁ * κ + vecMulVec y ρ) = 0) → τ φ Y₁ = 0)
    (htr : ∀ Z₁ y, ∀ φ ∈ SA, ∀ φ' ∈ SA, (∀ Y, ι φ' Y = ι φ (Y + (Z₁ * κ + vecMulVec y ρ))) → ∀ Y₁, τ φ' Y₁ = τ φ (Y₁ + Z₁))
    (hne : ∃ φ ∈ SA, τ φ ≠ 0) {Ψ : Matrix (Fin n) (Fin d₁) k → ℂ} (hΨ : Sup (Finset.univ.erase i) Ψ) :
    ∃ φ ∈ SA, Full (ι φ) ∧ τ φ = Ψ := by sorry
