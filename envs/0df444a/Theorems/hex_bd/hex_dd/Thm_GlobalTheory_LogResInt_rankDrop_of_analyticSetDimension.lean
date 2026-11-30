-- Prove2me | Theorems.hex_bd.hex_dd.Thm_GlobalTheory_LogResInt_rankDrop_of_analyticSetDimension
-- name    : GlobalTheory.LogResInt.rankDrop_of_analyticSetDimension
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:18:57.353349+00:00
-- url     : https://prove2.me/theorems/bdddb913-6d7a-5094-b922-8a2e94355d99
-- title:
--   Log Res Int: rank Drop of analytic Set Dimension
-- statement:
--   The Log Res Int construction uses the rank Drop of analytic Set Dimension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankDropOfAnalyticSetDimension.lean#L10-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankDropOfAnalyticSetDimension.lean#L10-L48

import Mathlib
import Definitions.hex_6d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasHoloImmOfFiniteClosedCover
import Definitions.hex_d2.hex_bf.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PointDimensionLtProjectiveLine_f9cea2a23bf32842
import Definitions.hex_ff.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankDropOfAnalyticSetDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogResInt
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions
noncomputable section

theorem GlobalTheory.LogResInt.rankDrop_of_analyticSetDimension (hP : GlobalTheory.Published.AnalyticSetDimension) :
    ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas d X) (m : ℕ) (Λ : Fin m → LocPot X) (σ : Fin m → X → X → ℂ),
    (∀ i, IsPotential A (Λ i) ∧ IsSection A (Λ i) (σ i)) →
    ∀ (Z : Set X) (n : ℕ), IsIrreducibleAnalytic A Z → (regularLocus A Z n).Nonempty →
    ¬ Z ⊆ boundary σ →
    ∀ (L : LocPot X) (s : X → X → ℂ), IsPotential A L → IsSection A L s → (∃ y ∈ Z, s y y ≠ 0) →
    (∀ C, IsIrreducibleComponent A (Z ∩ boundary σ) C → ∃ y ∈ C, s y y ≠ 0) →
    ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (B : FinHolAtlas n Y) (μ : Y → X),
    HoloMap B A μ → Set.range μ = Z → ∀ (r : ℕ) (W : Fin r → Set Y) (e : Fin (m + 1) → Fin r → ℕ),
    IsJointSNC B μ (Fin.cons L Λ) (Fin.cons s σ) W e →
    ∀ k, 1 ≤ e 0 k → (∃ i : Fin m, 1 ≤ e i.succ k) → RankDropAlong A μ B (W k) := by sorry
