-- Prove2me | Theorems.hex_90.hex_ef.Thm_GlobalTheory_LogResInt_onResolution
-- name    : GlobalTheory.LogResInt.onResolution
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:56:22.055036+00:00
-- url     : https://prove2.me/theorems/90ef1066-5e0c-57f2-ae54-dcd0583d8743
-- title:
--   Log Res Int: on Resolution
-- statement:
--   The Log Res Int construction uses the on Resolution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryPotentialSectionBound.lean#L15-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryPotentialSectionBound.lean#L15-L48

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_a4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPshExhaustionWeightsStatement
import Definitions.hex_a2.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSumIntegralLeMongeAmpereStatement
import Definitions.hex_b9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshPullbackHolomorphicStatement
import Definitions.hex_0f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableAbsLogNormSectionStatement
import Definitions.hex_a3.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereExhaustionLimitStatement
import Definitions.hex_91.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogResidueChernBoundProjectiveStatement
import Definitions.hex_fc.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSectionBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
open GlobalTheory GlobalTheory.LogResInt

theorem GlobalTheory.LogResInt.onResolution : ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas d X) (m : ℕ) (α : LocPot X) (Λ : Fin m → LocPot X) (σ : Fin m → X → X → ℂ) (c : ℝ),
    IsBoundarySetting A α Λ σ c →
    ∀ (L : LocPot X) (s : X → X → ℂ), IsPotential A L → IsSection A L s → (∀ y, normSec L s y ≤ 1) →
    ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (B : FinHolAtlas n Y),
    IsProjective B → ∀ (μ : Y → X) (hμ : HoloMap B A μ) (r : ℕ) (W : Fin r → Set Y)
    (e : Fin (m + 1) → Fin r → ℕ),
    IsJointSNC B μ (Fin.cons L Λ) (Fin.cons s σ) W e →
    (∀ k, 1 ≤ e 0 k → (∃ i : Fin m, 1 ≤ e i.succ k) → RankDropAlong A μ B (W k)) →
    chartSumInt B ((poincarePot α Λ σ c).pullback μ hμ.1) (μ ⁻¹' boundary σ)ᶜ
      (fun y => absLogNorm L s (μ y)) < ∞ := by sorry
