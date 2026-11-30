-- Prove2me | Theorems.hex_b3.hex_d7.Thm_GlobalTheory_CompanionTheory_Ar_Giv_tailTelescopeSucc
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.tailTelescopeSucc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:59:17.373468+00:00
-- url     : https://prove2.me/theorems/b3d7e15b-8d3d-5b02-b475-cd0a10f7485f
-- title:
--   Giv: tail Telescope Succ
-- statement:
--   The Giv construction uses the tail Telescope Succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TailBoundStatementHolds.lean#L70-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TailBoundStatementHolds.lean#L70-L201

import Mathlib
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
import Definitions.hex_a8.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompChartEventuallyEq
import Definitions.hex_a7.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TailBoundStatementHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open ReciprocityTheory.AnForm.P.TailBoundAlt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
noncomputable section

theorem GlobalTheory.CompanionTheory.Ar.Giv.tailTelescopeSucc {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas (e + 1) X) (Θ : Fin (e + 1) → LocPot X) (L : LocPot X) (s : X → X → ℂ) {n : ℕ}
    (m : Fin n → ℕ) (W : Fin n → Set X) (hΘ : ∀ i, IsPotential A (Θ i))
    (hΘp : ∀ i, IsPosPot A (Θ i)) (hL : IsPotential A L) (hs : IsSection A L s)
    (hsnc : IsSNC A L s m W) :
    ∃ K : ℝ, ∀ (M : ℝ) (v : Fin (e + 1) → X → ℝ), 0 ≤ M → (∀ i, A.Smooth (v i)) →
      (∀ i, IsPsh A (Θ i + LocPot.ofFun (v i))) → (∀ i y, -M - 1 ≤ v i y ∧ v i y ≤ 0) →
        mInt A Θ (logNormSec L s) - (M + 1) * K ≤
          mInt A (fun i => Θ i + LocPot.ofFun (v i)) (logNormSec L s) := by sorry
