-- Prove2me | Theorems.hex_d9.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_Giv_tailEnergyStep
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.tailEnergyStep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:58:52.496114+00:00
-- url     : https://prove2.me/theorems/d90f6036-16fb-57a9-9060-9faffcda49c1
-- title:
--   Giv: tail Energy Step
-- statement:
--   The Giv construction uses the tail Energy Step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TailBoundStatementHolds.lean#L13-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TailBoundStatementHolds.lean#L13-L68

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

theorem GlobalTheory.CompanionTheory.Ar.Giv.tailEnergyStep {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas (e + 1) X) (L : LocPot X) (s : X → X → ℂ) {n : ℕ} (m : Fin n → ℕ)
    (W : Fin n → Set X) (B : ∀ k, FinHolAtlas e (W k)) (hB : ∀ k, HoloMap (B k) A Subtype.val)
    (hL : IsPotential A L) (hs : IsSection A L s) (hsnc : IsSNC A L s m W)
    (P : LocPot X) (hP : IsPotential A P) (hPp : IsPsh A P) (C : ℝ) (hC : 0 ≤ C)
    (hCL : IsPsh A (P.rsmul C + L))
    (Φ : Fin e → LocPot X) (hΦ : ∀ i, IsPotential A (Φ i)) (hΦp : ∀ i, IsPsh A (Φ i))
    (v : X → ℝ) (hv : A.Smooth v) (M : ℝ) (hvb : ∀ y, -M - 1 ≤ v y ∧ v y ≤ 0) :
    mInt A (Fin.cons P Φ) (logNormSec L s) - (M + 1) * (∑ k, (m k : ℝ) *
        mInt (B k) (fun i => (Φ i).pullback Subtype.val continuous_subtype_val) (fun _ => 1) +
        C * mInt A (Fin.cons P Φ) (fun _ => 1)) ≤
      mInt A (Fin.cons (P + LocPot.ofFun v) Φ) (logNormSec L s) := by sorry
